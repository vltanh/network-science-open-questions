module

public import HighConnectivity.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HighConnectivity

variable {V : Type}

/-- Bound the simultaneous jumps by the sum of the single-vertex terms. See `lem:generator`. -/
theorem generator {I V : Type} (E : Finset I) (U : Finset V)
    (x y : I → V) (w : I → ℝ) (q r : V → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hq : ∀ h : V → ℝ, ∑ e ∈ E, w e * (h (x e) + h (y e)) = ∑ v ∈ U, q v * h v)
    (hr : ∀ v ∈ U, (q v - 1) * (r v ^ 2 - 1) ≤ 0) :
    ∑ e ∈ E, w e * (r (x e) * r (y e) - 1) ≤ (∑ v ∈ U, (r v ^ 2 - 1)) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), sum_mul]
  calc
    _ ≤ ∑ e ∈ E, w e * ((r (x e)^2-1) + (r (y e)^2-1)) := by
      apply sum_le_sum
      intro e he
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r (x e) - r (y e))]) (hw e he)
    _ = ∑ v ∈ U, q v * (r v^2 - 1) := hq (fun v => r v ^ 2 - 1)
    _ ≤ _ := sum_le_sum fun v hv => by linarith [hr v hv]

/-- Estimate the rate of accepted edges meeting a vertex set. See `lem:hitting`. -/
theorem hitting (k d a h x u : ℝ) (hd : 0 ≤ d) (ha : 0 < a)
    (hhk : h ≤ k) (hx : x ≤ k^2/2)
    (hu : h * (a-d) - x ≤ u) :
    h - (d*k+k^2/2)/a ≤ u/a := by
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ha]
  linarith [mul_le_mul_of_nonneg_right hhk hd]

/-- Deletion of a vertex with at most one internal neighbor preserves a small cut ratio. See `lem:trim`. -/
theorem trim (d b k e ε : ℝ) (hd : 3 ≤ d) (he : e ≤ 1)
    (hε : ε ≤ 1) (hb : b ≤ ε*k) : b - d + 2*e ≤ ε*(k-1) := by
  linarith

end HighConnectivity
