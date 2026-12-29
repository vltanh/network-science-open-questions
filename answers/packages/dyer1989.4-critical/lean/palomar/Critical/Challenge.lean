module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Critical

variable {I E : Type}

def supports (F : I → Fin 3 → Finset (Finset I)) (S : Finset I) :=
  ∀ i ∈ S, ∀ j, ∃ e ∈ F i j, e ⊆ S

def rows (R : Finset I) (a b : E → I → ℝ) (e : E) :=
  R.filter fun i => a e i ≠ 0 ∨ b e i ≠ 0

def projects (P : Finset E) (a b : E → I → ℝ) (i : I) (x y : ℝ) :=
  ∃ w : E → ℝ, (∑ e ∈ P, w e * a e i) = x ∧ (∑ e ∈ P, w e * b e i) = y

def rate (x : ℝ) :=
  x * Real.log x - (1-x) * Real.log (1-x) - 2*x

end Critical
-- END SHARED DEFINITIONS

open Critical
open scoped Classical

namespace CriticalChallenge

theorem equalPair (B : ℕ) :
    (∑ i ∈ range (B+1), (2*((i : ℝ)+1)/(((B : ℝ)+1)*((B : ℝ)+2)))^2) =
      2*(2*(B : ℝ)+3)/(3*((B : ℝ)+1)*((B : ℝ)+2)) := by sorry

theorem fibres (X Y : Type) [Fintype X] [Fintype Y] (g : X → Y)
    (p : X → ℝ) (q : Y → ℝ) (S : Finset X) (r : ℝ) (N : ℕ)
    (hq : ∀ y, 0 ≤ q y) (hs : ∑ y, q y ≤ 1) (hr : 0 ≤ r)
    (hp : ∀ x ∈ S, p x ≤ r * q (g x))
    (hn : ∀ y, #(S.filter fun x => g x = y) ≤ N) :
    ∑ x ∈ S, p x ≤ N * r := by sorry

theorem survives (I : Type) (F : I → Fin 3 → Finset (Finset I))
    (U S : Finset I) (h : supports F S) (hs : S ⊆ U)
    (i : I) (j : Fin 3) (hf : ∀ e ∈ F i j, ¬ e ⊆ U) :
    S ⊆ U.erase i := by sorry

theorem contraction (u : ℕ → ℝ) (hp : ∀ n, 0 ≤ u n)
    (hi : u 0 ≤ 1/4) (h : ∀ n, u (n+1) ≤ 16 * u n ^ 4) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by sorry

theorem touches (I E : Type) (R : Finset I) (P : Finset E) (a b : E → I → ℝ)
    (he : ∀ e ∈ P, #(rows R a b e) ≤ 3)
    (hp : ∀ i ∈ R, projects P a b i 1 0 ∧ projects P a b i 0 1) :
    2 * #R ≤ 3 * #P := by sorry

theorem pivotBound (Y : Type) (B k d t : ℕ) (hd : d+t = 2*k)
    (A : (Fin t → ℝ) → Y) (ha : Function.Injective A)
    (v : (Fin d → Fin (B+1)) → Y)
    (S : Finset ((Fin d → Fin (B+1)) × (Fin t → Fin (B+1))))
    (h : ∀ x ∈ S, A (fun i => ((x.2 i).val : ℝ)) = v x.1) :
    #S * (B+1)^t ≤ (B+1)^(2*k) := by sorry

theorem smallSet (z C : ℝ) (k t : ℕ) (hz : 0 < z) (hu : z ≤ 1)
    (hc : 1 ≤ C) (hl : 2*k ≤ 3*t) (ht : t ≤ 2*k) :
    ((C*z^2)^t / z^k)^3 ≤ (C^6*z)^k := by sorry

theorem treeEnergy (D : Type) [Fintype D] (x : D → ℝ) (y z : D → ℝ)
    (h : ∀ i, x i = y i + z i) :
    (∑ i, x i ^ 2) ≤ 2 * ∑ i, (y i ^ 2 + z i ^ 2) := by sorry

theorem traceBound (I : Type) [Fintype I] (p q : I → ℝ)
    (s ε : ℝ) (he : 0 ≤ ε) (E D : Finset I) (hd : Disjoint E D)
    (h : ∀ i, p i ≤ 1 ∧ q i ≤ 1)
    (hu : ∀ i ∉ E, p i ≤ 1/2+ε ∧ q i ≤ 1/2+ε)
    (hl : ∀ i ∈ D, p i ≤ 1/2-s ∨ q i ≤ 1/2-s)
    (ht : (Fintype.card I : ℝ) ≤ ∑ i, (p i + q i)) :
    s * D.card ≤ 2 * ε * Fintype.card I + E.card := by sorry

theorem entropyPeak (u x : ℝ) (hu : 1/2 < u) (hv : u < 1)
    (he : Real.log (1-u) = -2*u) (hx : 0 ≤ x) (hy : x ≤ 1) :
    rate x ≤ x * Real.log (u*(1-u)) := by sorry

end CriticalChallenge
