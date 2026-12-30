module

public import MayerRatios.StrictRod

@[expose] public section

namespace MayerRatios

open Finset Negative

/-- Positive surplus beyond the third rod coefficient forces a strict radial inequality. -/
theorem strictProfile {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hu : 9/8 < rooted f 2) (x : ℝ) (hx : 0 < x) (hr : x < (growth f)⁻¹) :
    let z := x * stepSeries (rooted f) x
    let w := z / (2+z)
    w * Real.exp (1-w) < x * growth f := by
  let u := rooted f
  let δ := 2 * rooted f 2 - 9/4
  let G := scaledDensity (stepSeries u)
  let F := fun t => G t * Real.exp (1-t*G t)
  have hδ : 0 < δ := by unfold δ; linarith
  have hg : 0 < growth f := Real.exp_pos _
  have hb := (growthBounds hd hf).2.2.1
  have hg₁ : 1 ≤ growth f := by simpa using (hb 1).1.trans (hb 1).2
  have ho (n : ℕ) :
      convolution u u n + forward (convolution (convolution u u) u) n / 4 +
        (if n = 1 then δ else 0) ≤ (n+1:ℝ)*u (n+1) := by
    by_cases e : n = 1
    · subst n
      obtain ⟨h0,h1,_⟩ := initialGrowth hd hf
      norm_num [convolution,forward,sum_range_succ,h0,h1,δ,u]
    · rw [ite_eq_right e,add_zero]
      exact universalODE hd hf n
  have slope (t : ℝ) (ht : t ∈ Set.Ioo 0 (growth f)⁻¹) :
      ∃ c, HasDerivAt F c t ∧ 0 < c := by
    obtain ⟨a,ha,ha'⟩ := ode_surplus hg hb ho ht.1.le ht.2
    have hp := (series_sum hg hb ht.1.le ht.2).2
    obtain ⟨h₀,h₁⟩ := geometric_denominator hg hg₁ hb ht.1.le ht.2
    obtain ⟨c,_,hc,_,hc',_⟩ := scaled_derivatives ht.1.le hp hδ.le ha ha' h₀ h₁
    have htg : 0 < 1-growth f*t := by
      rw [sub_pos,mul_comm,← lt_div_iff₀ hg,one_div]
      exact ht.2
    exact ⟨c,hc,lt_of_lt_of_le (div_pos
      (mul_pos (mul_pos hδ ht.1) (pow_pos htg 3)) (by norm_num)) hc'⟩
  have mono : StrictMonoOn F (Set.Ioo 0 (growth f)⁻¹) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t ht
      obtain ⟨_,hc,_⟩ := slope t ht
      exact hc.continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro t ht
      obtain ⟨_,hc,hc'⟩ := slope t ht
      exact hc.deriv.symm ▸ hc'
  obtain ⟨y,hxy,hy⟩ := exists_between hr
  have hy₀ := hx.trans hxy
  have bound : F y ≤ growth f := by
    apply (mul_le_mul_iff_right₀ hy₀).mp
    unfold F G scaledDensity
    rw [← mul_assoc,← mul_div_assoc]
    exact (radialProfile hd hf y hy₀.le hy).2
  have h := mul_lt_mul_of_pos_left ((mono ⟨hx,hr⟩ ⟨hy₀,hy⟩ hxy).trans_le bound) hx
  unfold F G scaledDensity at h
  rw [← mul_assoc,← mul_div_assoc] at h
  exact h

end MayerRatios
