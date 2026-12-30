module

public import MayerRatios.BarrierLapContinuous

@[expose] public section

namespace MayerRatios.Barrier.Interval

open Filter MeasureTheory Finset Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {z s : ℂ}

def term (f : Space 1 → ℝ) (s z : ℂ) (n : ℕ) (L : ℝ) : ℂ :=
  Complex.exp (-s*L) * (gasCoeff f (sectionBox L) (n+1) : ℂ) * z^(n+1)

def damped (f : Space 1 → ℝ) (s z : ℂ) (L : ℝ) : ℂ :=
  Complex.exp (-s*L) * (gasSum f (sectionBox L) z - 1)

def ideal (s z : ℂ) (n : ℕ) (L : ℝ) :=
  Real.exp (-s.re*L) * ((L*‖z‖)^(n+1) / (n+1).factorial)

lemma term_sum (hf : Repulsive f) (s z : ℂ) (L : ℝ) :
    HasSum (fun n => term f s z n L) (damped f s z L) := by
  have hh : HasSum (fun n => (gasCoeff f (sectionBox L) n : ℂ) * z^n)
      (gasSum f (sectionBox L) z) := (partition_summable hf L z).hasSum
  rw [← hasSum_nat_add_iff' 1,sum_range_one,
    Canon.gas_zero f (show MeasurableSet (sectionBox L) from measurableSet_Icc),
    Complex.ofReal_one,pow_zero,one_mul] at hh
  simpa only [term,damped,mul_assoc] using hh.mul_left (Complex.exp (-s*L))

lemma ideal_sum (s z : ℂ) (L : ℝ) :
    HasSum (fun n => ideal s z n L)
      (Real.exp ((‖z‖-s.re)*L) - Real.exp (-s.re*L)) := by
  have hh : HasSum (fun n : ℕ => (L*‖z‖)^n / n.factorial) (Real.exp (L*‖z‖)) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  rw [← hasSum_nat_add_iff' 1,sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,
    div_one] at hh
  have he := hh.mul_left (Real.exp (-s.re*L))
  rw [mul_sub,mul_one,← Real.exp_add,show -s.re*L + L*‖z‖ = (‖z‖-s.re)*L by ring] at he
  exact he

lemma ideal_integrable (hs : ‖z‖ < s.re) :
    IntegrableOn (fun L : ℝ => ∑' n, ideal s z n L) (Set.Ici 0) := by
  have h := lt_of_le_of_lt (norm_nonneg z) hs
  simp_rw [(ideal_sum s z _).tsum_eq]
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).sub
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0))

lemma term_bound (hf : Repulsive f) (s z : ℂ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    ‖term f s z n L‖ ≤ ideal s z n L := by
  have hg := Canon.gas_range hf (D := sectionBox L) measurableSet_Icc (finite_box L) (n+1)
  rw [section_volume,max_eq_left hL] at hg
  rw [term,ideal,norm_mul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.norm_real,
    Real.norm_of_nonneg hg.1,norm_pow,mul_assoc,mul_pow,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg.2 (by positivity))
    (Real.exp_pos _).le

lemma integrable_partition (hf : Repulsive f) (hs : ‖z‖ < s.re) :
    IntegrableOn (damped f s z) (Set.Ici 0) := by
  have hc : Continuous (damped f s z) := by
    unfold damped
    exact Continuous.mul (by fun_prop) ((continuous_partition hf z).sub continuous_const)
  apply Integrable.mono' (ideal_integrable hs) hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
  exact (term_sum hf s z L).norm_le_of_bounded (ideal_sum s z L).summable.hasSum
    (term_bound hf s z hL)

lemma sum_integral (hf : Nearest f) (hs : ‖z‖ < s.re) :
    HasSum (fun n => ∫ L in Set.Ici 0, term f s z n L) (∫ L in Set.Ici 0, damped f s z L) := by
  have hp := lt_of_le_of_lt (norm_nonneg z) hs
  refine hasSum_integral_of_dominated_convergence (F := term f s z) (ideal s z)
    (fun n => ?_) (fun n => ?_) (Eventually.of_forall fun L =>
      (ideal_sum s z L).summable) (ideal_integrable hs)
      (Eventually.of_forall (term_sum hf.toRepulsive s z))
  · exact (Integrable.mul_const (coefficient_laplace hf n hp).1 (z^(n+1))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
  exact term_bound hf.toRepulsive s z hL n

lemma geometric (hf : Repulsive f) (hs : ‖z‖ < s.re) : ‖z * omegaGap f s‖ < 1 := by
  have hp := lt_of_le_of_lt (norm_nonneg z) hs
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (omega_bound hf hp) (norm_nonneg z)).trans_lt
    (by rw [← div_eq_mul_inv]; exact (div_lt_one hp).mpr hs)

lemma partition_laplace (hf : Nearest f) (hs : ‖z‖ < s.re) :
    (∫ L in Set.Ici 0, damped f s z L) = (s^2)⁻¹ * z * (1 - z*omegaGap f s)⁻¹ := by
  have hp := lt_of_le_of_lt (norm_nonneg z) hs
  have hg := hasSum_geometric_of_norm_lt_one (geometric hf.toRepulsive hs)
  refine (sum_integral hf hs).unique ?_
  refine (hg.mul_left ((s^2)⁻¹ * z)).congr_fun fun n => ?_
  rw [show (∫ L in Set.Ici 0, term f s z n L) =
      ((s^2)⁻¹ * omegaGap f s ^ n) * z^(n+1) by
        simp only [term,integral_mul_const,(coefficient_laplace hf n hp).2],mul_pow,pow_succ]
  ring

end
end MayerRatios.Barrier.Interval
