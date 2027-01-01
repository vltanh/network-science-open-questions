module

public import ReceiverTest.PoissonVariance

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Projection

lemma count_eq (d : ℝ) (hd : 0 < d) : countMoment d = d * logMean d := by
  rw [countMoment,(poissonMean d hd).2.2.2,logMean]
  ring

lemma count_deriv (d : ℝ) (hd : 0 < d) :
    HasDerivAt countMoment (logMean d + d * deriv logMean d) d := by
  have he : countMoment =ᶠ[𝓝 d] fun x => x * logMean x := by
    filter_upwards [Ioi_mem_nhds hd] with x hx
    exact count_eq x hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa only [one_mul] using (hasDerivAt_id' d).fun_mul (logMean_deriv d hd).1.hasDerivAt

lemma slope_eq (d : ℝ) (hd : 0 < d) :
    deriv phi d = 2 * (deriv countMoment d - (1 + Real.log d)) := by
  rw [(phi_deriv d hd).deriv,(count_deriv d hd).deriv,(gap_deriv d hd).deriv,gap_eq d hd]
  field_simp
  ring

lemma centered (d : ℝ) (hd : 0 < d) (k : ℕ) :
    D d k - phi d = 2 * (k * Real.log (k:ℝ) - countMoment d -
      (1 + Real.log d) * ((k:ℝ) - d)) := by
  rw [D,countMoment]
  by_cases hk : k = 0
  · simp only [hk,Nat.cast_zero,zero_mul]
    ring
  rw [Real.log_div (by exact_mod_cast hk) hd.ne']
  ring

lemma residual (d : ℝ) (hd : 0 < d) (k : ℕ) :
    D d k - phi d - deriv phi d * ((k:ℝ) - d) =
      2 * (k * Real.log (k:ℝ) - countMoment d - deriv countMoment d * ((k:ℝ) - d)) := by
  rw [centered d hd,slope_eq d hd]
  ring

lemma centered_count (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * ((k:ℝ) - d)) 0 := by
  have h := (prob_first d hd).sub ((poissonMean d hd).1.mul_right d)
  rw [one_mul,sub_self] at h
  exact h.congr_fun fun k => by ring

lemma count_sum (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (k * Real.log (k:ℝ))) (countMoment d) := by
  rw [count_eq d hd,← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one]
  refine (((poissonMean d hd).2.2.1.hasSum).mul_left d).congr_fun fun k => ?_
  rw [← mul_assoc,← mul_assoc,prob_step]

lemma count_cross (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (k * Real.log (k:ℝ)) * ((k:ℝ) - d))
      (d * deriv countMoment d) := by
  have h : HasSum (fun k : ℕ => prob d k * (k * Real.log (k:ℝ)) * ((k:ℝ)-1))
      (d^2 * (logMean d + deriv logMean d)) := by
    rw [← hasSum_nat_add_iff' 2]
    norm_num [sum_range_succ]
    have hs := ((poissonMean d hd).2.2.1.hasSum.add (logMean_deriv d hd).2).mul_left (d^2)
    refine hs.congr_fun fun k => ?_
    rw [logStep,show prob d k * Real.log ((k:ℝ)+1) +
      prob d k * (Real.log ((k:ℝ)+2)-Real.log ((k:ℝ)+1)) =
        prob d k * Real.log ((k:ℝ)+2) by ring,← mul_assoc (d^2),shifted_prob]
    ring
  rw [(count_deriv d hd).deriv]
  have h' := h.add ((count_sum d hd).mul_right (1-d))
  rw [count_eq d hd,show d^2 * (logMean d + deriv logMean d) + d*logMean d*(1-d) =
    d * (logMean d + d*deriv logMean d) by ring] at h'
  exact h'.congr_fun fun k => by ring

lemma covariance (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (D d k - phi d) * ((k:ℝ) - d)) (d*deriv phi d) := by
  have h := (((count_cross d hd).sub ((centered_count d hd).mul_right (countMoment d))).sub
    ((central_moments d hd).1.mul_right (1 + Real.log d))).mul_left 2
  rw [slope_eq d hd]
  rw [show 2*(d*deriv countMoment d - 0*countMoment d - d*(1 + Real.log d)) =
    d*(2*(deriv countMoment d - (1 + Real.log d))) by ring] at h
  exact h.congr_fun fun k => by rw [centered d hd]; ring

lemma residual_square (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (D d k - phi d - deriv phi d*((k:ℝ)-d))^2)
      (projectedVariance d) := by
  have h := ((devianceSquareSum d hd).1.sub ((covariance d hd).mul_right (2*deriv phi d))).add
    ((central_moments d hd).1.mul_right ((deriv phi d)^2))
  rw [show devianceVariance d - d*deriv phi d*(2*deriv phi d) + d*(deriv phi d)^2 =
    projectedVariance d by unfold projectedVariance; ring] at h
  exact h.congr_fun fun k => by ring

lemma residual_pos (d : ℝ) (hd : 0 < d) : 0 < projectedVariance d := by
  have hm : ∃ k : ℕ, D d k - phi d - deriv phi d*((k:ℝ)-d) ≠ 0 := by
    by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    norm_num [D,Real.log_div (by norm_num : (2:ℝ) ≠ 0) hd.ne',
      Real.log_div one_ne_zero hd.ne'] at h₀ h₁ h₂
    linarith only [h₀,h₁,h₂,Real.log_pos (by norm_num : (1:ℝ) < 2)]
  obtain ⟨k,hk⟩ := hm
  rw [← (residual_square d hd).tsum_eq]
  exact (residual_square d hd).summable.tsum_pos
    (fun j => mul_nonneg (prob_nonneg _ hd j) (sq_nonneg _)) k
    (mul_pos (by unfold prob; positivity) (sq_pos_of_ne_zero hk))

end Projection

/-- The Poisson covariance and projection identities. See `lem:mean`. -/
theorem projectedMoments (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (k * Real.log (k:ℝ))) (countMoment d) ∧
    HasSum (fun k : ℕ => prob d k * (D d k - phi d) * ((k:ℝ)-d)) (d*deriv phi d) ∧
    HasSum (fun k : ℕ => prob d k * (D d k - phi d - deriv phi d*((k:ℝ)-d))^2)
      (projectedVariance d) ∧ 0 < projectedVariance d := by
  exact ⟨Projection.count_sum d hd,Projection.covariance d hd,Projection.residual_square d hd,
    Projection.residual_pos d hd⟩

end ReceiverTest
