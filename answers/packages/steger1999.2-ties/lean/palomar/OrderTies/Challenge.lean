module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace OrderTies

/-- A letter in the geometric expansion at time t. With a middle edge the
two turns are at opposite endpoints. Otherwise there is one turn. -/
structure Letter (V E : Type) where
  t : ℕ
  u : V
  v : V
  i : E
  j : E
  middle : Option E

variable {V E : Type}

/-- Edge incidences actually inspected by this letter. -/
def Letter.ports (a : Letter V E) : List (V × E) :=
  [(a.u,a.i),(a.v,a.j)] ++
    match a.middle with
    | none => []
    | some g => [(a.u,g),(a.v,g)]

/-- A turn forbids a loop. A pair of turns forbids a repeated edge. -/
def Letter.fires (r : E → ℕ) (a : Letter V E) : Prop :=
  a.i ≠ a.j ∧ r a.i ≤ a.t ∧ r a.j ≤ a.t ∧
    match a.middle with
    | none => a.u = a.v
    | some g => a.u ≠ a.v ∧ a.t < r g

/-- Change the vertex and site names, retaining the time and middle role. -/
def Letter.move (s : Equiv.Perm V) (p : Equiv.Perm E) (a : Letter V E) : Letter V E :=
  ⟨a.t, s a.u, s a.v, p a.i, p a.j, a.middle.map p⟩

/-- Every test in the word fires, uses real incidences and avoids the frontier. -/
def allowed (inc cut : V × E → Prop) (r : E → ℕ) (w : List (Letter V E)) : Prop :=
  ∀ a ∈ w, a.fires r ∧ ∀ b ∈ a.ports, inc b ∧ ¬ cut b

/-- The cut and layer marks inspected by a word, with multiplicities. -/
def marks {C : Type} (tag : V × E → C) (w : List (Letter V E)) : List C :=
  (w.flatMap Letter.ports).map tag

/-- Each forbidden pair has two orientations. Each oriented letter has half the coefficient. -/
def weight (w : List (Letter V E)) : ℝ :=
  (w.map fun a => (2 * (a.t : ℝ) * (2 * a.t - 1))⁻¹).prod

/-- Sum of terms with a prescribed value of a statistic. -/
def fibre {Ω I : Type} [Fintype Ω] (p : Ω → ℝ) (f : Ω → I) (i : I) : ℝ :=
  ∑ x, if f x = i then p x else 0

/-- First differing increment with room for all subsequent increments on the
smaller branch and for the width of the test interval. -/
def ahead {J : Type} [Fintype J] [LinearOrder J] (w : ℝ) (f g : J → ℝ) : Prop :=
  ∃ j, (∀ k, k < j → f k = g k) ∧
    f j + (∑ k ∈ univ.filter (j < ·), f k) + w < g j

/-- An interval test on a successful common experiment. -/
def hit {I Ω J : Type} [Fintype J] (base : Ω → ℝ) (Y : Ω → I → J → ℝ)
    (good : Ω → Prop) (x w : ℝ) (o : Ω) (i : I) : Prop :=
  good o ∧ base o + (∑ j, Y o i j) ∈ Set.Icc x (x + w)

/-- Probability of an interval for a finite measure and statistic. -/
def window {G : Type} [Fintype G] (u z : G → ℝ) (x w : ℝ) : ℝ :=
  ∑ g, if z g ∈ Set.Icc x (x + w) then u g else 0

/-- Add the product of the unused margins, normalized by their common mass. -/
def fill {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (a : I → J → ℝ) (d : ℝ) (i : I) (j : J) : ℝ :=
  a i j + (p i - ∑ k, a i k) * (q j - ∑ k, a k j) / d

/-- A finite switching experiment. For every set of graphs, its reference mass is
covered up to ε by successful draws. The increments Y are ordered along the
cycle lengths. The components are indexed by the strata in a finite box. -/
def represented {G : Type} [Fintype G] (u z : G → ℝ) (w B ε : ℝ) : Prop :=
  ∃ (a b l : ℕ) (p : Fin a → ℝ) (μ base : Fin b → ℝ)
    (Y : Fin b → Fin a → Fin l → ℝ) (draw : Fin b → Fin a → G) (good : Fin b → Prop),
    (∀ i, 0 ≤ p i ∧ p i ≤ B) ∧ (∑ i, p i) ≤ 1 ∧
    (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o) = 1 ∧
    (∀ o, good o → ∀ i, z (draw o i) = base o + ∑ j, Y o i j) ∧
    (∀ o, good o → ∀ i j, 0 ≤ Y o i j) ∧
    (∀ o, good o → ∀ i k, i ≠ k →
      ahead w (Y o i) (Y o k) ∨ ahead w (Y o k) (Y o i)) ∧
    (∀ A : G → Prop, (∑ g, if A g then u g else 0) ≤
      ε + ∑ i, p i * (∑ o, if good o ∧ A (draw o i) then μ o else 0))

end OrderTies
-- END SHARED DEFINITIONS

open OrderTies
open scoped Classical

namespace OrderTiesChallenge

theorem orderEntropy {Ω : Type} [Fintype Ω] (W : Ω → ℝ) (Z : ℝ)
    (hw : ∀ x, 0 < W x) (hz : 0 < Z) (ha : ∑ x, W x = Fintype.card Ω * Z) :
    (∑ x, W x) * Real.log Z ≤ ∑ x, W x * Real.log (W x) := by sorry

theorem pinBound {Ω I : Type} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (f : Ω → I) (i : I) (K : ℝ)
    (exchange : ∀ j, ∃ s : Equiv.Perm Ω, (∀ x, f x = i ↔ f (s x) = j) ∧
      ∀ x, f x = i → p x ≤ K * p (s x)) :
    Fintype.card I * fibre p f i ≤ K * ∑ x, p x := by sorry

theorem markSum {I T : Type} [Fintype I] [Fintype T] [DecidableEq I]
    (charge : (I → T) → ℝ) (cost : I → T → ℝ) (b : I → ℝ) (K : ℝ)
    (hk : 0 ≤ K) (hn : ∀ i t, 0 ≤ cost i t)
    (h : ∀ a, charge a ≤ K * ∏ i, cost i (a i))
    (tail : ∀ i, ∑ t, cost i t ≤ b i) :
    ∑ a, charge a ≤ K * ∏ i, b i := by sorry

theorem wordTransport {V E C : Type} (s : Equiv.Perm V) (p : Equiv.Perm E)
    (inc inc' cut cut' : V × E → Prop) (r r' : E → ℕ) (tag tag' : V × E → C)
    (rank : ∀ e, r' (p e) = r e)
    (safe : ∀ v e, (inc (v,e) ∧ ¬ cut (v,e)) ↔
      (inc' (s v,p e) ∧ ¬ cut' (s v,p e)))
    (tags : ∀ v e, inc (v,e) → ¬ cut (v,e) → tag' (s v,p e) = tag (v,e))
    (w : List (Letter V E)) (hw : allowed inc cut r w) :
    let w' := w.map (Letter.move s p)
    allowed inc' cut' r' w' ∧ weight w' = weight w ∧ marks tag' w' = marks tag w ∧
      w'.map (Letter.move s.symm p.symm) = w := by sorry

theorem dyadicLoss {I : Type} [Fintype I] (c k f : I → ℕ) (b : ℕ)
    (h : ∀ i, c i ≤ k i)
    (forward : ∀ i, b < c i → ∃ j, f i < f j ∧ c i ≤ k j)
    (r : I) : k r + ∑ i, c i ≤ (∑ i, k i) + b := by sorry

theorem switchGap {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (u : X → ℝ) (v : Y → ℝ) (f : X → Y) (g : Y → X)
    (forward : ∀ x ∈ A, f x ∈ B) (back : ∀ y ∈ B, g y ∈ A)
    (left : ∀ x ∈ A, g (f x) = x) (right : ∀ y ∈ B, f (g y) = y)
    (same : ∀ x ∈ A, u x = v (f x)) (low high : ℝ)
    (hl : low ≤ ∑ x ∈ Aᶜ, u x) (hh : ∑ y ∈ Bᶜ, v y ≤ high) :
    low - high ≤ (∑ x, u x) - ∑ y, v y := by sorry

theorem completeCoupling {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (a : I → J → ℝ) (d : ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (row : ∀ i, ∑ j, a i j ≤ p i) (col : ∀ j, ∑ i, a i j ≤ q j)
    (hd : 0 < d) (mass : ∑ i, ∑ j, a i j = 1 - d) :
    (∀ i j, a i j ≤ fill p q a d i j) ∧
    (∀ i, ∑ j, fill p q a d i j = p i) ∧ (∀ j, ∑ i, fill p q a d i j = q j) := by sorry

theorem orderedSums {J : Type} [Fintype J] [LinearOrder J] (w : ℝ) (f g : J → ℝ)
    (hn : ∀ j, 0 ≤ g j) (h : ahead w f g) : (∑ j, f j) + w < ∑ j, g j := by sorry

theorem boxBound {I Ω J : Type} [Fintype I] [Fintype Ω] [Fintype J] [LinearOrder J]
    (p : I → ℝ) (μ base : Ω → ℝ) (Y : Ω → I → J → ℝ) (good : Ω → Prop)
    (x w B ε F : ℝ) (hb : 0 ≤ B) (cap : ∀ i, p i ≤ B)
    (hn : ∀ o, 0 ≤ μ o) (ht : ∑ o, μ o = 1)
    (steps : ∀ o, good o → ∀ i j, 0 ≤ Y o i j)
    (split : ∀ o, good o → ∀ i l, i ≠ l →
      ahead w (Y o i) (Y o l) ∨ ahead w (Y o l) (Y o i))
    (approx : F ≤ ε + ∑ i, p i * (∑ o, if hit base Y good x w o i then μ o else 0)) :
    F ≤ ε + B := by sorry

theorem pairBound {G : Type} [Fintype G] (p u z : G → ℝ) (w C b : ℝ)
    (hp : ∀ g, 0 ≤ p g) (one : ∑ g, p g = 1) (hc : 0 ≤ C)
    (dom : ∀ g, p g ≤ C * u g) (small : ∀ x, window u z x (2*w) ≤ b) :
    ∑ g, p g * window p z (z g - w) (2*w) ≤ C * b := by sorry

theorem windowCap {G : Type} [Fintype G] (u z : G → ℝ) (x w B ε : ℝ)
    (hb : 0 ≤ B) (rep : represented u z w B ε) : window u z x w ≤ ε + B := by sorry

theorem pairLimit {G : ℕ → Type} [∀ n, Fintype (G n)]
    (p u z : ∀ n, G n → ℝ) (w : ℕ → ℝ) (C : ℝ) (hc : 0 < C)
    (hp : ∀ᶠ n in atTop, ∀ g, 0 ≤ p n g)
    (ht : ∀ᶠ n in atTop, ∑ g, p n g = 1)
    (dom : ∀ᶠ n in atTop, ∀ g, p n g ≤ C * u n g)
    (rep : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, represented (u n) (z n) (2*w n) η η) :
    Tendsto (fun n => ∑ g, p n g * window (p n) (z n) (z n g - w n) (2*w n))
      atTop (nhds 0) := by sorry

end OrderTiesChallenge
