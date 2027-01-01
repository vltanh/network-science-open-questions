module

public import ReceiverTest.GoodSetting
public import ReceiverTest.CubicLaw
public import ReceiverTest.Stochastic

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

namespace Concentration

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C d : ℝ} {μ : Measure (Row n)}

private lemma state_mgf (p f : State → ℝ) (hp : ∀ s, 0 ≤ p s) (hu : ∑ s, p s = 1)
    (hm : ∑ s, p s*f s = 0) (hb : ∀ s, |f s| ≤ 1) :
    (∑ s, p s * Real.exp (f s)) ≤ Real.exp (∑ s, p s * (f s)^2) := by
  have he (s) : Real.exp (f s) ≤ 1 + f s + (f s)^2 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := f s) (by simpa using hb s)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    linarith only [(abs_le.mp h).2]
  calc
    _ ≤ ∑ s, p s*(1 + f s + (f s)^2) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (he s) (hp s)
    _ = (∑ s, p s * (f s)^2) + 1 := by
      simp only [mul_add, mul_one, sum_add_distrib, hu, hm]
      ring
    _ ≤ _ := Real.add_one_le_exp _

private lemma exponential_average {I : Type} [Fintype I] (L : Cubic.Law I State)
    (f : I → State → ℝ) (A : ℝ)
    (hm : ∀ i, ∑ s, L.p i s * f i s = 0)
    (hb : ∀ i s, |f i s| ≤ 1)
    (hv : ∑ i, ∑ s, L.p i s * (f i s)^2 ≤ A) :
    Cubic.avg L.mass (fun y => Real.exp (∑ i, f i (y i))) ≤ Real.exp A := by
  have he : Cubic.avg L.mass (fun y => Real.exp (∑ i, f i (y i))) =
      ∏ i, ∑ s, L.p i s * Real.exp (f i s) := by
    rw [Fintype.prod_sum]
    unfold Cubic.avg
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, ← Real.exp_sum]
    rfl
  rw [he]
  apply le_trans _ (Real.exp_le_exp.mpr hv)
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · exact fun i _ => sum_nonneg fun s _ =>
      mul_nonneg (L.nonneg i s) (Real.exp_pos _).le
  · exact fun i _ => state_mgf _ _ (L.nonneg i) (L.total i) (hm i) (hb i)

namespace Setting

variable (H : Setting x b c C d μ)
include H

lemma penalty_tail :
    Real.exp (scale c C - Real.log n ^ 2) ≤ 1 / (n:ℝ)^3 := by
  calc
    _ ≤ Real.exp (-((3:ℕ) * Real.log n)) := by
      apply Real.exp_le_exp.mpr
      norm_num
      nlinarith only [H.large, H.log_one, mul_le_mul_of_nonneg_right H.large H.log_pos.le,
        mul_le_mul_of_nonneg_left H.log_one (zero_le_one.trans H.scale_one)]
    _ = _ := by rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log H.npos, one_div]

variable [IsProbabilityMeasure μ]

private lemma mgf (f : Pair n → State → ℝ)
    (hm : ∀ e, ∑ s, weight x b e s * f e s = 0)
    (hb : ∀ e s, |f e s| ≤ 1)
    (hv : ∑ e, ∑ s, weight x b e s * (f e s)^2 ≤ scale c C) :
    (∫ ω, Real.exp (∑ e, f e (observed e ω)) ∂μ) ≤ Real.exp (scale c C) := by
  let L : Cubic.Law (Pair n) State :=
    ⟨weight x b, fun e s => (H.params.weight_pos e s).le, H.params.weight_sum⟩
  let F := fun y : Pair n → State => Real.exp (∑ e, f e (y e))
  have hint := L.integral_eq measurable_observed H.indep H.law F
  exact hint.trans_le (exponential_average L f (scale c C) hm hb hv)

lemma one_sided (f : Pair n → State → ℝ)
    (hm : ∀ e, ∑ s, weight x b e s * f e s = 0)
    (hb : ∀ e s, |f e s| ≤ 1)
    (hv : ∑ e, ∑ s, weight x b e s * (f e s)^2 ≤ scale c C) :
    μ.real {ω | Real.log n ^ 2 < ∑ e, f e (observed e ω)} ≤ 1 / (n:ℝ)^3 := by
  have hi := Cubic.integrable_states (μ := μ) (measurable_observed (n := n))
    (fun y => Real.exp (∑ e, f e (y e)))
  have hn := Real.exp_pos (Real.log n ^ 2)
  have hh : ∀ ω ∈ {ω | Real.log n ^ 2 < ∑ e, f e (observed e ω)},
      Real.exp (Real.log n ^ 2) ≤ Real.exp (∑ e, f e (observed e ω)) :=
    fun _ hω => Real.exp_le_exp.mpr (le_of_lt hω)
  apply (markov_event μ _ _ _ hn hi (fun _ => (Real.exp_pos _).le) hh).trans
  apply (div_le_div_of_nonneg_right (H.mgf f hm hb hv) hn.le).trans
  rw [← Real.exp_sub]
  exact H.penalty_tail

lemma bounded_sum (f : Pair n → State → ℝ) (σ : ℝ) (hs : 0 < σ)
    (hm : ∀ e, ∑ s, weight x b e s * f e s = 0)
    (hb : ∀ e s, |f e s| ≤ σ)
    (hv : ∑ e, ∑ s, weight x b e s * (f e s)^2 ≤ scale c C * σ^2) :
    Likely μ (cost n) (fun ω => |∑ e, f e (observed e ω)| ≤ σ * Real.log n ^ 2) := by
  let g := fun e s => f e s / σ
  have hg (e) : ∑ s, weight x b e s * g e s = 0 := by
    simp only [g, ← mul_div_assoc, ← sum_div, hm, zero_div]
  have hg' (e s) : |g e s| ≤ 1 := by
    rw [show g e s = f e s / σ from rfl, abs_div, abs_of_pos hs, div_le_one hs]
    exact hb e s
  have hg'' : ∑ e, ∑ s, weight x b e s * (g e s)^2 ≤ scale c C := by
    simp only [g, div_pow, ← mul_div_assoc, ← sum_div]
    exact (div_le_iff₀ (sq_pos_of_pos hs)).mpr hv
  have hp := H.one_sided g hg hg' hg''
  have hn := H.one_sided (fun e s => -g e s)
    (by intro e; simp only [mul_neg, sum_neg_distrib, hg, neg_zero])
    (by simpa using hg') (by simpa using hg'')
  have hu := (measureReal_union_le _ _).trans (add_le_add hp hn)
  refine (measureReal_mono ?_).trans (hu.trans_eq (by unfold cost; ring))
  intro ω hω
  simp only [Set.mem_ofPred_eq, not_le] at hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, g, sum_neg_distrib, ← sum_div]
  rw [← lt_abs, abs_div, abs_of_pos hs, lt_div_iff₀ hs, mul_comm]
  exact hω

end Setting

end Concentration
end Dense
end ReceiverTest
