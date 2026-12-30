module

public import MayerRatios.Range
public import MayerRatios.RodEquality
public import MayerRatios.Profile
public import MayerRatios.ScreenRate
public import MayerRatios.BranchLaw

@[expose] public section

namespace MayerRatios.Value

open Filter Topology Finset
open scoped Classical
noncomputable section

open Away

variable {d : ℕ} {f : Space d → ℝ} {x : ℝ}

lemma coeff (hd : 0 < d) (hf : Repulsive f) (n : ℕ) : 0 ≤ rooted f n :=
  zero_le_one.trans ((growthBounds hd hf).2.2.1 n).1

lemma inside_sum (hd : 0 < d) (hf : Repulsive f)
    (hx : 0 ≤ x) (hr : x ≤ (growth f)⁻¹) :
    Summable (fun n => rooted f n * x^(n+1) / (n+1:ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg
    (mul_nonneg (coeff hd hf n) (pow_nonneg hx _)) (by positivity)) ?_ (edgeSum hd hf).1
  exact fun n => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hr _) (coeff hd hf n)) (by positivity)

def marked (f : Space d → ℝ) (n : ℕ) := (n+1:ℝ) * rooted f n

lemma density_one (hd : 0 < d) (hf : Repulsive f)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) : 1 ≤ stepSeries (rooted f) x := by
  have h := (rooted_has hd hf hx hr).1.le_tsum 0
    (fun n _ => mul_nonneg (coeff hd hf n) (pow_nonneg hx _))
  rw [pow_zero,mul_one,(initialGrowth hd hf).1] at h
  exact h

private lemma density_zero (hd : 0 < d) (hf : Repulsive f) :
    stepSeries (rooted f) 0 = 1 := by
  unfold stepSeries
  rw [tsum_eq_single 0]
  · simp [(initialGrowth hd hf).1]
  · intro n hn
    simp [zero_pow hn]

/-- The marked series is the derivative of xU. -/
lemma mark_sum (hd : 0 < d) (hf : Repulsive f)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    HasSum (fun n => marked f n * x^n)
      (stepSeries (rooted f) x + x*(stepSeries (plain f) x * stepSeries (rooted f) x)) := by
  have hs := (rooted_has hd hf hx hr).1
  obtain ⟨a,ha,he⟩ := Negative.bounded_series_derivative (g := growth f)
    (Real.exp_pos _) (fun n => ⟨coeff hd hf n,((growthBounds hd hf).2.2.1 n).2⟩) hx hr hs
  rw [ha.unique (rooted_deriv hd hf hx hr)] at he
  have h : HasSum (fun n : ℕ => (n:ℝ) * rooted f n * x^n)
      (x*(stepSeries (plain f) x * stepSeries (rooted f) x)) := by
    rw [← hasSum_nat_add_iff' 1,sum_range_one,Nat.cast_zero,zero_mul,zero_mul,sub_zero]
    refine (he.mul_left x).congr_fun fun n => ?_
    rw [Nat.cast_succ,pow_succ]
    ring
  refine (hs.hasSum.add h).congr_fun fun n => ?_
  unfold marked
  ring

lemma density_derivative (hd : 0 < d) (hf : Repulsive f)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    HasDerivAt (fun t => t * stepSeries (rooted f) t) (stepSeries (marked f) x) x := by
  have h := (hasDerivAt_id' x).mul (rooted_deriv hd hf hx hr)
  rw [one_mul,← (mark_sum hd hf hx hr).tsum_eq] at h
  exact h

private lemma plain_derivative (hd : 0 < d) (hf : Repulsive f)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    HasDerivAt (edgePressure (plain f)) (stepSeries (plain f) x) x :=
  Tonks.pressure_derivative (plain_nonneg hf) (fun _ h => (lower_plain hd hf h.1 h.2).1)
    ⟨hx,hr⟩

private lemma log_identity (hd : 0 < d) (hf : Repulsive f)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    edgePressure (plain f) x = Real.log (stepSeries (rooted f) x) := by
  let F (t : ℝ) := edgePressure (plain f) t - Real.log (stepSeries (rooted f) t)
  have hdF (t : ℝ) (ht : t ∈ Set.Icc 0 x) : HasDerivAt F 0 t := by
    have ht' := ht.2.trans_lt hr
    have hp := (rooted_has hd hf ht.1 ht').2
    have h := (plain_derivative hd hf ht.1 ht').sub ((rooted_deriv hd hf ht.1 ht').log hp.ne')
    rw [mul_div_cancel_right₀ _ hp.ne',sub_self] at h
    exact h
  have hz : F 0 = 0 := by simp [F,edgePressure,density_zero hd hf]
  rw [← sub_eq_zero]
  change F x = 0
  rcases hx.eq_or_lt with e|e
  · exact e ▸ hz
  obtain ⟨_,_,h⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) e
    (fun t ht => (hdF t ht).continuousAt.continuousWithinAt)
    (fun t ht => hdF t ⟨ht.1.le,ht.2.le⟩)
  rw [hz,sub_zero,sub_zero,eq_div_iff e.ne',zero_mul] at h
  exact h.symm

private lemma deficit_term (hd : 0 < d) (hf : Repulsive f) (n : ℕ) :
    2 * (rooted f n - plain f n / (n+1:ℝ)) ≤ marked f n - plain f n := by
  by_cases hn : n = 0
  · subst n
    have h := plain_rates hf 0
    norm_num [convolution,(initialGrowth hd hf).1,(initialGrowth hd hf).2.1] at h
    norm_num [marked,(initialGrowth hd hf).1,← h]
  have hn' : (2:ℝ) ≤ n+1 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith
  have h : plain f n ≤ (n+1:ℝ)*rooted f n := (Cycle.log_bound hf n).1
  have hp := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (h.trans_eq (mul_comm _ _)))
  refine (mul_le_mul_of_nonneg_right hn' hp).trans (le_of_eq ?_)
  rw [marked,mul_sub,mul_div_cancel₀ _ (by positivity)]

/-- The constant and linear terms vanish in xU minus log U. -/
lemma deficit (hd : 0 < d) (hf : Repulsive f) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    let U := stepSeries (rooted f) x
    let χ := stepSeries (marked f) x
    let L := stepSeries (plain f) x
    L ≤ χ ∧ 2 * (x*U - Real.log U) ≤ x*(χ-L) := by
  intro U χ L
  have hm : HasSum (fun n => marked f n * x^n) χ :=
    (mark_sum hd hf hx hr).summable.hasSum
  have hl : HasSum (fun n => plain f n * x^n) L := (lower_plain hd hf hx hr).1.hasSum
  have hu : HasSum (fun n => rooted f n * x^n) U := (rooted_has hd hf hx hr).1.hasSum
  have hs : Summable (fun n => plain f n * x^(n+1) / (n+1:ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => div_nonneg
      (mul_nonneg (plain_nonneg hf n) (pow_nonneg hx _)) (by positivity))
      (fun n => ?_) (hu.mul_left x).summable
    rw [div_le_iff₀ (by positivity),pow_succ]
    have h : plain f n ≤ (n+1:ℝ) * rooted f n := (Cycle.log_bound hf n).1
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (pow_nonneg hx n) hx)]
  have hq : HasSum (fun n => plain f n * x^(n+1) / (n+1:ℝ)) (Real.log U) := by
    rw [show Real.log U = _ from (log_identity hd hf hx hr).symm]
    exact hs.hasSum
  refine ⟨hasSum_le (fun n => mul_le_mul_of_nonneg_right (Cycle.log_bound hf n).1
    (pow_nonneg hx n)) hl hm,?_⟩
  refine hasSum_le ?_ (((hu.mul_left x).sub hq).mul_left 2) ((hm.sub hl).mul_left x)
  intro n
  have h := mul_le_mul_of_nonneg_right (deficit_term hd hf n) (pow_nonneg hx (n+1))
  rw [pow_succ,div_eq_mul_inv] at h ⊢
  linarith only [h]

lemma mark_identity (hd : 0 < d) (hf : Repulsive f) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    let U := stepSeries (rooted f) x
    let χ := stepSeries (marked f) x
    let L := stepSeries (plain f) x
    (1-x*U)*χ = U - x*U*(χ-L) := by
  intro U χ L
  have h : χ = U + x*(L*U) := (mark_sum hd hf hx hr).tsum_eq
  rw [h]
  ring

lemma edge_gain (hd : 0 < d) (hf : Repulsive f) (hx : 0 ≤ x) (hr : x ≤ (growth f)⁻¹) :
    let r := (growth f)⁻¹
    r-x ≤ edgePressure (rooted f) r - edgePressure (rooted f) x := by
  intro r
  have he := (edgeSum hd hf).1
  have hs := inside_sum hd hf hx hr
  unfold edgePressure
  rw [← he.tsum_sub hs]
  let v (n : ℕ) := rooted f n * r^(n+1) / (n+1:ℝ) - rooted f n * x^(n+1) / (n+1:ℝ)
  have hv (n : ℕ) : 0 ≤ v n := sub_nonneg.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hr _) (coeff hd hf n)) (by positivity))
  have h₀ : r-x = v 0 := by simp [v,(initialGrowth hd hf).1]
  exact h₀.le.trans ((he.sub hs).le_tsum 0 (fun n _ => hv n))

end
end MayerRatios.Value
