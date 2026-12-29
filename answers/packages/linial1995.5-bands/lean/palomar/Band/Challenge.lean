module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Band

def hit (u x : ℕ) : ℝ := if u = x then 1 else 0

def window (m u z : ℕ) := ∑ i ∈ range m, hit u (z+i)

def variation (m u v z : ℕ) :=
  ∑ i ∈ range m, |window m u (z+i) - window m v (z+i)|

variable {V Ω : Type} [Fintype V] [Fintype Ω]

def cost (w : List V → V → ℝ) : {k : ℕ} → List V → (Fin k → V) → ℝ
  | 0, _, _ => 1
  | _k+1, p, x => w p (x 0) * cost w (x 0 :: p) (Fin.tail x)

def load (bin : V → ℕ) (u : ℕ) := ∑ i, hit u (bin i)

def delta (bin : V → ℕ) (u v : ℕ) (i : V) := hit u (bin i) - hit v (bin i)

def link (bin : V → ℕ) (e : ℕ × ℕ) := load bin e.1 - load bin e.2

def energy (B : Ω → V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (j : ℕ) (o : Ω) :=
  ∑ e ∈ S j, (2^j * link (B o) e)^6

/-- A chain of histogram differences from an empty bin to each occupied bin. -/
def Routes (bin : V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (J : ℕ) :=
  ∀ x : V, ∃ p : ℕ → ℕ × ℕ, (∀ j < J, p j ∈ S j) ∧
    load bin (bin x) = ∑ j ∈ range J, link bin (p j)

def key (bin : V → ℕ) (x : V) := Fintype.card V * bin x + (Fintype.equivFin V x).val

def rank (bin : V → ℕ) (x : V) :=
  (univ.filter fun y => key bin y < key bin x).card

def Layout (bin : V → ℕ) (A : ℝ) :=
  Function.Injective (rank bin) ∧ (∀ x, rank bin x < Fintype.card V) ∧
    ∀ x y : V, bin x ≤ bin y →
      (rank bin y : ℝ) ≤ rank bin x + (↑(bin y - bin x) + 1 : ℝ) * A

end Band
-- END SHARED DEFINITIONS

open Band
open scoped Classical

namespace BandChallenge

theorem cancellation (m u h z : ℕ) :
    variation m u (u+h) z ≤ 2 * (m:ℝ) ∧ variation m u (u+h) z ≤ 2 * (h:ℝ) := by sorry

theorem saving (m u h z : ℕ) (ε y : ℝ) (hm : 0 < m) (he : 0 < ε)
    (hy : 0 < y) (hp : 1 ≤ ε*m*y^9) :
    variation m u (u+h) z ^ 3 ≤
      (2*(m:ℝ)^2*ε*y^15)^3 * (ε*h)^2 := by sorry

theorem orientation (near : Fin 6 → Fin 6)
    (hn : ∀ i, near i ≠ i) :
    3 ≤ (univ.filter (fun i => near i < i)).card ∨
    3 ≤ (univ.filter (fun i => i < near i)).card := by sorry

theorem packing {V : Type} [Fintype V] (w : List V → V → ℝ) (b : ℝ)
    (hw : ∀ p x, 0 ≤ w p x) (hb : 0 ≤ b) (hs : ∀ p, ∑ x, w p x ≤ b)
    (k : ℕ) (p : List V) : (∑ x : Fin k → V, cost w p x) ≤ b^k := by sorry

theorem sixth {V Ω : Type} [Fintype V] [Fintype Ω]
    (B : Ω → V → ℕ) (u v : ℕ) (w : List V → V → ℝ) (b H : ℝ)
    (hw : ∀ p x, 0 ≤ w p x) (hb : 0 ≤ b) (hs : ∀ p, ∑ x, w p x ≤ b)
    (hr : 0 ≤ H) (σ : Equiv.Perm (Fin 6 → V))
    (ht : ∀ x : Fin 6 → V, (∑ o, ∏ i, delta (B o) u v (x i)) ≤
      H * (cost w [] x + cost w [] (σ x))) :
    (∑ o, link (B o) (u,v) ^ 6) ≤ 2*H*b^6 := by sorry

theorem chaining {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω]
    (B : Ω → V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (J : ℕ) (A : ℝ)
    (ha : 0 < A) (hr : ∀ o, Routes (B o) S J)
    (he : ∀ j < J, ∑ o, energy B S j o ≤ (Fintype.card Ω:ℝ)*A^6*(1/2)^j) :
    ∃ o, ∀ x : V, load (B o) (B o x) ≤ 4*A := by sorry

theorem ordering {V : Type} [Fintype V] (bin : V → ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hb : ∀ x, load bin (bin x) ≤ a) : Layout bin a := by sorry

theorem layout {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω]
    (B : Ω → V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (J : ℕ) (A C : ℝ)
    (ha : 0 < A) (hc : 0 < C) (hr : ∀ o, Routes (B o) S J)
    (hs : ∀ j < J, ((S j).card : ℝ) ≤ C*256^j)
    (hm : ∀ j < J, ∀ e ∈ S j, C*(256:ℝ)^(2*j)*(∑ o, link (B o) e ^ 6) ≤
        (Fintype.card Ω : ℝ)*A^6) :
    ∃ o, Layout (B o) (4*A) := by sorry

end BandChallenge
