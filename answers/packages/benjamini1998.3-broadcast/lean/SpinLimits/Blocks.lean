module

public import SpinLimits.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace SpinLimits



/-- A single refinement subtracts the parent prediction. See `lem:refine`. -/
theorem refineCell (s : Finset ℕ) (mass spin : ℝ) (w a y : ℕ → ℝ)
    (hm : layer s w a = mass) :
    layer s w y - mass*spin = layer s w (fun i => y i - a i * spin) := by
  rw [← hm]
  unfold layer
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Only diagonal terms of an orthogonal quadratic form contribute. See `lem:orthogonal`. -/
theorem orthogonal (s : Finset ℕ) (w v : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, K i j = if i = j then v i else 0) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j) = ∑ i ∈ s, (w i)^2 * v i := by
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · simp [hK i hi i hi, pow_two]
  intro j hj hji
  simp [hK i hi j hj, Ne.symm hji]

/-- The overlap of translated windows is a tent. See `lem:length`. -/
theorem lengthKernel (t x y : ℝ) :
    overlap t x y = max (t - |x-y|) 0 := by
  unfold overlap
  rcases le_total x y with h|h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith : -y ≤ -x),
      abs_of_nonpos (by linarith : x-y ≤ 0)]
    ring_nf
  rw [min_eq_left (by linarith), max_eq_right (by linarith : -x ≤ -y),
    abs_of_nonneg (by linarith : 0 ≤ x-y)]
  ring_nf

/-- A layer has a strictly contracting variance ratio. See `lem:rate`. -/
theorem decayRate (b l : ℝ) (hb : 0 < b) (hl : b < l^2) :
    0 < b/l^2 ∧ b/l^2 < 1 := by
  have hl' : 0 < l^2 := lt_trans hb hl
  exact ⟨div_pos hb hl', (div_lt_one hl').mpr hl⟩

/-- A subquadratic log moment generating function excludes positive Gaussian variance. See `lem:gauss`. -/
theorem nonGaussian (M : ℝ → ℝ) (v : ℝ) (hv : 0 < v) (hm : Thin M) :
    ¬ ∀ t : ℝ, 0 < t → M t = v*t^2/2 := by
  intro he
  obtain ⟨A, hA⟩ := hm (v/4) (by linarith)
  let t := 4*(|A|+1)/v
  have ht : 0 < t := by unfold t; positivity
  have he' : t*v = 4*(|A|+1) := by unfold t; field_simp
  have h₁ := hA t ht
  rw [he t ht] at h₁
  have h₂ : A < t*v/4 := by rw [he']; linarith [le_abs_self A]
  linarith [mul_lt_mul_of_pos_right h₂ ht]

end SpinLimits
