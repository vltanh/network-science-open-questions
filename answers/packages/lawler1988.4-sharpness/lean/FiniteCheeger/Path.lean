module

public import FiniteCheeger.Envelope

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

variable {r : ℝ}

theorem diffPos (hr : 0 < r) (hu : r < 1) : 0 < 1 - r^2 := by nlinarith
theorem driftPos (hr : 0 < r) (hu : r < 1) : 0 < drift r :=
  div_pos (diffPos hr hu) (by positivity)

theorem driftLt (hr : 0 < r) : drift r < 1 := by
  rw [drift, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Mass, incident conductance and flow divergence on the path, `lem:rates`. -/
theorem pathRates {r : ℝ} (hr : 0 < r) (hu : r < 1) (i : ℕ) :
    0 < first r ∧ 0 < scale r i ∧ 0 < edge r i ∧
    edge r 0 = drift r * first r ∧ edge r 0 ≤ first r ∧
    edge r (i+1) + edge r i = scale r (i+1) ∧
    edge r (i+1) - edge r i = drift r * scale r (i+1) := by
  have hd := diffPos hr hu
  have hp : 0 < first r := by unfold first; positivity
  have hs : 0 < scale r i := by unfold scale; positivity
  have h0 : edge r 0 = drift r * first r := by
    unfold edge forward scale drift first
    simp only [pow_zero]
    field_simp
  refine ⟨hp,hs,by unfold edge forward; positivity,h0,?_,?_,?_⟩
  · rw [h0]
    exact mul_le_of_le_one_left hp.le (driftLt hr).le
  · unfold edge scale forward
    rw [pow_succ]
    field_simp
    ring
  · unfold edge scale forward drift
    rw [pow_succ]
    field_simp
    ring

private theorem telescope (hr : 0 < r) (hu : r < 1) (N : ℕ) (g : ℕ → ℝ) :
    drift r * volume N r g =
      (∑ i ∈ range N, edge r i * (g i - g (i+1))) + edge r N * g N := by
  induction N with
  | zero =>
    have h := (pathRates hr hu 0).2.2.2.1
    simp [volume,h,mul_assoc]
  | succ N ih =>
    have h := (pathRates hr hu N).2.2.2.2.2.2
    rw [volume,sum_range_succ,sum_range_succ]
    rw [volume] at ih
    linarith only [ih,congrArg (fun t => t * g (N+1)) h]

/-- All cuts satisfy the prescribed bound, with equality on the whole path, `thm:path`. -/
theorem pathCut {r : ℝ} (hr : 0 < r) (hu : r < 1) (N : ℕ) (g : ℕ → ℝ) :
    drift r * volume N r g ≤ boundary N r g 0 ∧
    drift r * volume N r (fun _ => 1) = boundary N r (fun _ => 1) 0 := by
  rw [telescope hr hu, telescope hr hu]
  constructor
  · rw [boundary,sub_zero]
    refine add_le_add (sum_le_sum ?_) (mul_le_mul_of_nonneg_left (le_abs_self _)
      (pathRates hr hu N).2.2.1.le)
    exact fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (pathRates hr hu i).2.2.1.le
  simp [boundary]

private theorem splitCut (hr : 0 < r) (hu : r < 1) (N : ℕ) (f g : ℕ → ℝ) :
    drift r * (volume N r f + volume N r g) ≤ boundary N r f 0 + boundary N r g 0 := by
  rw [mul_add]
  exact add_le_add (pathCut hr hu N f).1 (pathCut hr hu N g).1

private theorem complementCut (N : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    boundary N r (fun i => 1 - f i) 0 = boundary N r f 1 := by
  unfold boundary
  simp only [sub_zero]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
  rw [abs_sub_comm]

/-- Two paths joined at a massive center have the same conductance, `thm:twins`. -/
theorem twinCut {r L : ℝ} (hr : 0 < r) (hu : r < 1) (N : ℕ)
    (hL : 2 * volume N r (fun _ => 1) ≤ L) (f g : ℕ → ℝ) {z : ℝ}
    (hz : z = 0 ∨ z = 1) :
    drift r * min (total N r L f g z)
      (total N r L (fun i => 1 - f i) (fun i => 1 - g i) (1-z)) ≤
      boundary N r f z + boundary N r g z ∧
    drift r * min (total N r L (fun _ => 1) (fun _ => 0) 0)
      (total N r L (fun _ => 0) (fun _ => 1) 1) =
      boundary N r (fun _ => 1) 0 + boundary N r (fun _ => 0) 0 ∧
    2 * edge r N ≤ L := by
  have hd := driftPos hr hu
  have he : drift r * volume N r (fun _ => 1) = edge r N := by
    simpa [boundary] using (pathCut hr hu N f).2
  have ho : 0 < edge r N := (pathRates hr hu N).2.2.1
  have hv : 0 < volume N r (fun _ => 1) := pos_of_mul_pos_right (he.symm ▸ ho) hd.le
  have hc : 2 * edge r N ≤ L := by
    rw [← he]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv.le (driftLt hr).le)
      (by norm_num : (0:ℝ) ≤ 2)).trans hL
  refine ⟨?_,?_,hc⟩
  · rcases hz with rfl|rfl
    · have h := mul_le_mul_of_nonneg_left
        (min_le_left (total N r L f g 0)
          (total N r L (fun i => 1-f i) (fun i => 1-g i) (1-0))) hd.le
      exact h.trans (by simpa [total] using splitCut hr hu N f g)
    · have h := mul_le_mul_of_nonneg_left
        (min_le_right (total N r L f g 1)
          (total N r L (fun i => 1-f i) (fun i => 1-g i) (1-1))) hd.le
      apply h.trans
      simpa [total,complementCut] using
        splitCut hr hu N (fun i => 1 - f i) (fun i => 1 - g i)
  have h0 : volume N r (fun _ => 0) = 0 := by simp [volume]
  have hl : 0 ≤ L := by linarith
  simp [total,h0,min_eq_left (show volume N r (fun _ => 1) ≤
       volume N r (fun _ => 1) + L by linarith), he, boundary]

end FiniteCheeger
