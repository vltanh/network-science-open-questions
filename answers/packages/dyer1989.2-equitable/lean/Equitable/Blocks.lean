module

public import Equitable.Certificates

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Equitable

variable {V : Type} [Fintype V]

/-- Mistakes in a ranked selection fit into a tail on one side. See `lem:sample`. -/
theorem sampleErrors (I : Type) (F N : Finset I) (f : I → ℝ) (z : ℝ) (b : ℕ)
    (he : F.card = N.card) (ho : ∀ i ∈ F, ∀ j ∈ N, f j ≤ f i)
    (hf : (F.filter (fun i => z ≤ f i)).card ≤ b)
    (hn : (N.filter (fun j => f j < z)).card ≤ b) : F.card ≤ b := by
  by_cases h : ∀ i ∈ F, z ≤ f i
  · rw [filter_true_of_mem h] at hf
    exact hf
  push Not at h
  obtain ⟨i, hi, hx⟩ := h
  have h' : ∀ j ∈ N, f j < z := fun j hj => lt_of_le_of_lt (ho i hi j hj) hx
  rw [filter_true_of_mem h'] at hn
  exact he.trans_le hn

/-- The bounds from disjoint rectangles suffice for larger switches. See `lem:block`. -/
theorem blockTest (a c p d u v w : ℝ) (ha : u*p ≤ a) (hc : v*p ≤ c)
    (hp : 0 < p) (he : d ≤ 2*w*p) (hg : 2*w < u+v) :
    d < a+c := by
  linarith [mul_lt_mul_of_pos_right hg hp]

/-- Displaced vertices affect at most their incident positions. See `lem:contaminated`. -/
theorem contaminated (x y a b h : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ h) (hb : b ≤ h) :
    a*y + b*x ≤ h*(x+y) := by
  linarith [mul_le_mul_of_nonneg_right ha hy, mul_le_mul_of_nonneg_right hb hx]

end Equitable
