module

public import MayerRatios.AngularSeries

@[expose] public section

namespace MayerRatios.Angular

open Filter Topology Finset
open scoped Classical
noncomputable section

variable {t b r c α : ℝ} {a : ℕ × ℕ → ℝ} {z : ℂ}

private lemma major_nonneg (ht : 0 < t) (ha : ∀ i, 0 ≤ a i) (hb : 0 ≤ b)
    (i : ℕ × ℕ) : 0 ≤ major t a b i := by
  have hi := ha i
  unfold major
  positivity

private lemma norm_block (t : ℝ) (ha : ∀ i, 0 ≤ a i) (i : ℕ × ℕ) (z : ℂ) :
    ‖block t a i z‖ = a i * ‖z‖^i.1 * ‖1 + t*z‖^i.2 := by
  rw [block,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_of_nonneg (ha i)]

private lemma inside (ht : 0 < t) (ha : ∀ i, 0 ≤ a i)
    (hz : ‖z‖ < r) (i : ℕ × ℕ) : ‖block t a i z‖ ≤ major t a r i := by
  have hp : 0 < r := (norm_nonneg z).trans_lt hz
  have hu : ‖1 + t*z‖ ≤ 1 + t*r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_of_nonneg ht.le]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hz.le ht.le) _
  rw [norm_block t ha,major]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le _)
    (ha i)) (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity)
    (mul_nonneg (ha i) (by positivity))

private lemma exponential (hα : 0 < α) {k m : ℕ} (h : c*k ≤ m) :
    Real.exp (α*c)^k * Real.exp (-α)^m ≤ 1 := by
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left h hα.le]

private lemma outside (ht : 0 < t) (ha : ∀ i, 0 ≤ a i) (hα : 0 < α) (hb : 0 < b)
    (hz : ‖z‖ < b * Real.exp (α*c)) (hw : ‖1 + t*z‖ < (1+t*b)*Real.exp (-α))
    (i : ℕ × ℕ) (hi : c*i.1 ≤ i.2) : ‖block t a i z‖ ≤ major t a b i := by
  rw [norm_block t ha]
  calc
    _ ≤ a i * (b * Real.exp (α*c))^i.1 * ((1+t*b)*Real.exp (-α))^i.2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le _)
        (ha i)) (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (by positivity)
        (mul_nonneg (ha i) (by positivity))
    _ = major t a b i * (Real.exp (α*c)^i.1 * Real.exp (-α)^i.2) := by
      rw [major,mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (major_nonneg ht ha hb.le i) (exponential hα hi)

/-- A common summable majorant in the open region around the evaluation point. -/
lemma bound (ht : 0 < t) (ha : ∀ i, 0 ≤ a i) (hα : 0 < α) (hb : 0 < b)
    (hr : ‖z‖ < r) (hz : ‖z‖ < b * Real.exp (α*c)) (hw : ‖1 + t*z‖ < (1+t*b)*Real.exp (-α))
    (i : ℕ × ℕ) : ‖block t a i z‖ ≤ major t a b i + major t (slice c a) r i := by
  rcases lt_or_ge (i.2:ℝ) (c*i.1) with hi|hi
  · have he : major t (slice c a) r i = major t a r i := by
      simp only [major,slice,ite_eq_left hi]
    rw [he]
    exact (inside ht ha hr i).trans (le_add_of_nonneg_left (major_nonneg ht ha hb.le i))
  · exact (outside ht ha hα hb hz hw i hi).trans (le_add_of_nonneg_right
      (major_nonneg ht (slice_nonneg c ha) ((norm_nonneg z).trans hr.le) i))

lemma shrink (hz : ‖z‖ < Real.exp (α*c)) (hw : ‖1 + t*z‖ < (1+t)*Real.exp (-α)) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ‖z‖ < b * Real.exp (α*c) ∧
      ‖1 + t*z‖ < (1+t*b)*Real.exp (-α) := by
  have h₁ : Continuous (fun b : ℝ => b * Real.exp (α*c)) := by fun_prop
  have h₂ : Continuous (fun b : ℝ => (1+t*b)*Real.exp (-α)) := by fun_prop
  have h : ∀ᶠ b : ℝ in 𝓝[<] 1, 0 < b ∧ b < 1 ∧ ‖z‖ < b * Real.exp (α*c) ∧
      ‖1 + t*z‖ < (1+t*b)*Real.exp (-α) := by
    have e₁ := (h₁.tendsto' 1 _ (one_mul _)).eventually (eventually_gt_nhds hz)
    have e₂ := (h₂.tendsto' 1 ((1+t)*Real.exp (-α)) (by simp)).eventually (eventually_gt_nhds hw)
    filter_upwards [(eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin,e₁.filter_mono nhdsWithin_le_nhds,e₂.filter_mono nhdsWithin_le_nhds]
      with b h0 h1 h2 h3
    exact ⟨h0,h1,h2,h3⟩
  exact h.exists

private lemma strict_triangle (ht : 0 < t) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    ‖1 + t*z‖ < 1+t := by
  have he : (1+t)^2 - ‖1 + t*z‖^2 = t*‖z-1‖^2 + t*(1+t)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h₂ := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz (n := 2))
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [← sub_pos,he]
  positivity

lemma enter (ht : 0 < t) (hc : 0 < c) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    ∃ α : ℝ, 0 < α ∧ ‖z‖ < Real.exp (α*c) ∧
      ‖1 + t*z‖ < (1+t)*Real.exp (-α) := by
  have hf : Continuous (fun α : ℝ => (1+t)*Real.exp (-α)) := by fun_prop
  have he := (hf.tendsto' 0 (1+t) (by simp)).eventually
    (eventually_gt_nhds (strict_triangle ht hz hne))
  obtain ⟨α,hα,h⟩ := (eventually_mem_nhdsWithin.and
    (he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))).exists
  exact ⟨α,hα,hz.trans_lt (Real.one_lt_exp_iff.mpr (mul_pos hα hc)),h⟩

end
end MayerRatios.Angular
