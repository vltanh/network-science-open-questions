module

public import ReceiverTest.CenteredMoments
public import ReceiverTest.DevianceBound
public import ReceiverTest.Expansion
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma phi_bounds (d : ℝ) (hd : 0 < d) : 0 ≤ phi d ∧ phi d ≤ 2 := by
  have h := abs_le.mp (poissonVanish.1 d hd)
  rw [← neg_div,div_le_div_iff_of_pos_right (by positivity : 0 < 2*d),
    div_le_div_iff_of_pos_right (by positivity : 0 < 2*d)] at h
  constructor <;> linarith

lemma devianceMeanSum (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (D d k - phi d)) 0 := by
  have h := (poissonMean d hd).2.1.sub ((poissonMean d hd).1.mul_right (phi d))
  rw [one_mul,sub_self] at h
  exact h.congr_fun fun k => by ring

lemma devianceSquareSum (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (D d k - phi d)^2) (devianceVariance d) ∧
    HasSum (fun k : ℕ => prob d k * (D d k)^2) (devianceVariance d+(phi d)^2) := by
  have h₄ := (central_moments d hd).2.1
  have sm : Summable (fun k : ℕ => prob d k * (D d k)^2) := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (prob_nonneg d hd k) (sq_nonneg _)) ?_
      ((h₄.mul_left 4).div_const (d^2)).summable
    intro k
    obtain ⟨l,u⟩ := quadratic_bounds k d (Nat.cast_nonneg _) hd
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l u 2) (prob_nonneg d hd k))
    apply le_of_eq
    ring
  have h := sm.hasSum.sub (((poissonMean d hd).2.1.mul_right (2*phi d)).sub
    ((poissonMean d hd).1.mul_right ((phi d)^2)))
  have h' : HasSum (fun k : ℕ => prob d k * (D d k - phi d)^2)
      ((∑' k : ℕ, prob d k * (D d k)^2) - (phi d)^2) := by
    rw [show (phi d)^2 = phi d*(2*phi d) - 1*(phi d)^2 by ring]
    exact h.congr_fun fun k => by ring
  unfold devianceVariance
  rw [h'.tsum_eq,sub_add_cancel]
  exact ⟨h',sm.hasSum⟩

private lemma third_point (d : ℝ) (hd : 0 < d) (k : ℕ) :
    |D d k - phi d|^3 ≤ 8*((k:ℝ)-d)^6/d^3+8 := by
  obtain ⟨l,u⟩ := quadratic_bounds k d (Nat.cast_nonneg _) hd
  obtain ⟨hl,hu⟩ := phi_bounds d hd
  rcases le_total (phi d) (D d k) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h' := pow_le_pow_left₀ (sub_nonneg.mpr h) ((sub_le_self _ hl).trans u) 3
    apply le_trans h'
    rw [show (2*((k:ℝ)-d)^2/d)^3 = 8*((k:ℝ)-d)^6/d^3 by ring]
    linarith
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    have h' := pow_le_pow_left₀ (sub_nonneg.mpr h) ((sub_le_self _ l).trans hu) 3
    linarith only [h',show 0 ≤ 8*((k:ℝ)-d)^6/d^3 by positivity]

lemma devianceThird (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ d, a ≤ d →
      ∃ b ≤ C, HasSum (fun k : ℕ => prob d k * |D d k - phi d|^3) b := by
  refine ⟨8*(15+25/a+1/a^2)+8, by positivity, ?_⟩
  intro d had
  have hd := ha.trans_le had
  have h := ((((central_moments d hd).2.2).mul_left 8).div_const (d^3)).add
    ((poissonMean d hd).1.mul_right 8)
  have le (k : ℕ) : prob d k * |D d k - phi d|^3 ≤
      8*(prob d k*((k:ℝ)-d)^6)/d^3 + prob d k*8 := by
    refine (mul_le_mul_of_nonneg_left (third_point d hd k) (prob_nonneg d hd k)).trans ?_
    apply le_of_eq; ring
  have sm : Summable (fun k : ℕ => prob d k * |D d k - phi d|^3) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (prob_nonneg d hd k) (by positivity))
      le h.summable
  refine ⟨_, (hasSum_le le sm.hasSum h).trans ?_,sm.hasSum⟩
  rw [show 8*(15*d^3+25*d^2+d)/d^3 = 8*(15+25/d+1/d^2) by field_simp,one_mul]
  gcongr

lemma phi_large : Tendsto phi atTop (𝓝 1) := by
  have h : Tendsto (fun d : ℝ => 2/d^2 + 1/(6*d)) atTop (𝓝 0) := by
    have h₂ := (tendsto_pow_atTop (by norm_num : 2 ≠ 0) (α := ℝ)).const_div_atTop 2
    have h₁ := (tendsto_id.const_mul_atTop (by norm_num : 0 < (6:ℝ))).const_div_atTop 1
    simpa only [id_eq,zero_add] using h₂.add h₁
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [Real.norm_eq_abs]
  have h' := abs_sub_abs_le_abs_sub (phi d-1) (1/(6*d))
  rw [abs_of_pos (by positivity : 0 < 1/(6*d))] at h'
  linarith only [h',(poissonExpansion d hd).1]

lemma phi_small {d : ℕ → ℝ} (h₀ : ∀ᶠ i in atTop, 0 < d i)
    (h : Tendsto d atTop (𝓝 0)) : Tendsto (fun i => phi (d i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => 2*((d i)^2 - d i * Real.log (d i))) atTop (𝓝 0) := by
    have hl := (Real.continuous_mul_log.tendsto 0).comp h
    simpa using ((h.pow 2).sub hl).const_mul 2
  refine squeeze_zero' (h₀.mono fun _ hd => (phi_bounds _ hd).1) ?_ ht
  filter_upwards [h₀] with i hi
  obtain ⟨_,_,hs,he⟩ := poissonMean (d i) hi
  have hu := hasSum_le (fun k : ℕ => mul_le_mul_of_nonneg_left
    (show Real.log ((k:ℝ)+1) ≤ k by
      simpa using Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (k:ℝ)+1))
      (prob_nonneg _ hi k)) hs.hasSum (prob_first _ hi)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hu hi.le]

end ReceiverTest
