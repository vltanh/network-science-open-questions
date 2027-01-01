module

public import CliqueSubdivisions.GrowingWide
public import CliqueSubdivisions.GrowthHistogram

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Pivot Forest Histogram

variable {n D : ℕ} {α β γ ε : ℝ}

variable {d : ℕ}

/-- The independent experiment at the prescribed tilt. -/
def weights (D : ℕ) (γ : ℝ) (n : ℕ) : EdgeSet n → ℝ :=
  independent (probAt n (saddle D γ n))

lemma weights_nonneg (D : ℕ) (γ : ℝ) (n : ℕ) : ∀ S, 0 ≤ weights D γ n S :=
  let hp := Growth.probAt_mem n (saddle D γ n)
  independent_nonneg hp.1 hp.2

lemma weights_sum (D : ℕ) (γ : ℝ) (n : ℕ) : ∑ S, weights D γ n S = 1 :=
  independent_sum _ _

private lemma low_atom {x : ℝ} (hx : 0 ≤ x) {i : ℕ} (hi : (i:ℝ) ≤ x/4) :
    poissonAtom x i ≤ Real.exp (-(x/4)) * poissonAtom (x/2) i := by
  have he : (2:ℝ)^i ≤ Real.exp (x/4) := by
    apply (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le i).trans
    rw [← Real.exp_natCast_mul,mul_one]
    exact Real.exp_le_exp.mpr hi
  have hp : x^i ≤ Real.exp (x/4) * (x/2)^i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
    rw [← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold poissonAtom
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (Real.exp_pos (-x)).le) (by positivity)).trans ?_
  rw [← mul_assoc,← Real.exp_add,show -x+x/4 = -(x/4)+-(x/2) by ring,
    Real.exp_add,mul_div_assoc,mul_div_assoc,mul_assoc]

private lemma low_prob {x : ℝ} (hx : 0 ≤ x) {b : ℕ} (hb : (b:ℝ) ≤ x/4) :
    0 ≤ 1-tail x b ∧ 1-tail x b ≤ Real.exp (-(x/4)) := by
  rw [tail,sub_sub_cancel]
  change 0 ≤ ∑ i ∈ range b, poissonAtom x i ∧ _
  refine ⟨sum_nonneg fun i _ => atom_nonneg hx i, ?_⟩
  have hs : ∑ i ∈ range b, poissonAtom (x/2) i ≤ 1 := by
    have ha := Histogram.atom_sum (x/2)
    exact (ha.summable.sum_le_tsum _ fun i _ => atom_nonneg (by positivity) i).trans_eq ha.tsum_eq
  refine (sum_le_sum (g := fun i => Real.exp (-(x/4)) * poissonAtom (x/2) i) ?_).trans ?_
  · intro i hi
    exact low_atom hx ((Nat.cast_le.mpr (mem_range.mp hi).le).trans hb)
  · rw [← mul_sum]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hs

private lemma tail_large {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, (b n:ℝ) ≤ x n/4) :
    Tendsto (fun n => tail (x n) (b n)) atTop (𝓝 1) := by
  have hz := hx.eventually (eventually_ge_atTop 0)
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hx.atTop_div_const (by norm_num : (0:ℝ) < 4)))
  have ht : Tendsto (fun n => 1-tail (x n) (b n)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ he
    · filter_upwards [hz,hb] with n hn h
      exact (low_prob hn h).1
    · filter_upwards [hz,hb] with n hn h
      exact (low_prob hn h).2
  simpa only [sub_sub_cancel,sub_zero] using ht.const_sub 1

private lemma supply_transfer (h : Admissible D γ) (hd : 4 ≤ d)
    (ht : exponent D γ (d+1) < 0) (b : ℕ → ℕ) {L : ℝ}
    (hl : Tendsto (fun n => tail (degreeRates n (saddle D γ n) (d-4)) (b n))
      atTop (𝓝 L)) :
    Tendsto (fun n => prob (weights D γ n) (hubs d (b n))) atTop (𝓝 L) := by
  have hh := Growth.histogram_limit (saddle D γ) (eventually_pos D γ) h.zero h.fast
  have he := ((hh.add ((pow_vanish ht).mul_const 2)).const_mul 2)
  rw [zero_mul,add_zero,mul_zero] at he
  have hb : ∀ᶠ n in atTop,
      |prob (weights D γ n) (hubs d (b n)) - tail (degreeRates n (saddle D γ n) (d-4)) (b n)| ≤
        2 * (variation (graphMass (weights D γ n)) (poissonSequence (degreeRates n (saddle D γ n))) +
          (n:ℝ)^exponent D γ (d+1) * 2) := by
    filter_upwards [eventually_gt_atTop 0,
      h.zero.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with n hn hz
    rw [← power_eq hn,pow_succ,← mul_assoc]
    exact Marginal.supply_error hd _ _ (weights_nonneg D γ n) (saddle_pos hn _ _) hz
  have hlo := hl.sub he
  have hup := hl.add he
  rw [sub_zero] at hlo
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hb] with n hn
    have hm := neg_le.mp (abs_le.mp hn).1
    rw [neg_sub] at hm
    exact sub_le_comm.mp hm
  · filter_upwards [hb] with n hn
    exact sub_le_iff_le_add'.mp (abs_le.mp hn).2

private lemma rate_eq (hn : 0 < n) (D : ℕ) (γ : ℝ) (hd : 4 ≤ d) :
    degreeRates n (saddle D γ n) (d-4) =
      Real.exp (-saddle D γ n) * (n:ℝ)^exponent D γ d / d.factorial := by
  unfold degreeRates poissonAtom
  rw [Nat.sub_add_cancel hd,← power_eq hn]
  ring

private lemma exp_one (h : Admissible D γ) :
    Tendsto (fun n => Real.exp (-saddle D γ n)) atTop (𝓝 1) := by
  simpa only [neg_zero,Real.exp_zero] using h.zero.neg.rexp

lemma count_rare (h : Admissible D γ) (hd : 4 ≤ d) (ht : exponent D γ d < 0) :
    Tendsto (fun n => prob (weights D γ n) (hubs d 1)) atTop (𝓝 0) := by
  have ht' : exponent D γ (d+1) < 0 := by
    unfold exponent at *
    push_cast
    linarith only [ht,div_neg_of_neg_of_pos (sub_neg.mpr h.small) h.degree]
  apply supply_transfer h hd ht' (fun _ => 1)
  have hz : Tendsto (fun n => degreeRates n (saddle D γ n) (d-4)) atTop (𝓝 0) := by
    have hl := ((exp_one h).mul (pow_vanish ht)).div_const (d.factorial:ℝ)
    rw [mul_zero,zero_div] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (rate_eq hn D γ hd).symm
  simpa [tail] using hz.neg.rexp.const_sub 1

lemma count_many (h : Admissible D γ) (hd : 4 ≤ d)
    (ht : exponent D γ (d+1) < 0) (hα : 0 < α) (ha : α < exponent D γ d)
    (b : ℕ → ℕ) (hb : ∀ n, (b n:ℝ) ≤ 2*(n:ℝ)^α) :
    Tendsto (fun n => prob (weights D γ n) (hubs d (b n))) atTop (𝓝 1) := by
  apply supply_transfer h hd ht b
  have hf : 0 < (d.factorial:ℝ) := by positivity
  have hl : ∀ᶠ n : ℕ in atTop, (n:ℝ)^exponent D γ d / (2*d.factorial) ≤
      degreeRates n (saddle D γ n) (d-4) := by
    filter_upwards [eventually_gt_atTop 0,
      (exp_one h).eventually_const_le (show (1:ℝ)/2 < 1 by norm_num)] with n hn he
    rw [rate_eq hn D γ hd,← div_div]
    apply div_le_div_of_nonneg_right _ hf.le
    rw [div_eq_inv_mul,← one_div]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  apply tail_large (tendsto_atTop_mono' _ hl
    ((pow_infty (hα.trans ha)).atTop_div_const (by positivity))) b
  filter_upwards [hl, smaller ha (16*(d.factorial:ℝ))] with n hn he
  apply (hb n).trans
  refine le_trans ?_ (div_le_div_of_nonneg_right hn (by norm_num : (0:ℝ) ≤ 4))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),le_div_iff₀ (by positivity)]
  linarith only [he]

lemma lower_good (h : Bounds D α) (hε : 0 < ε) :
    ∀ᶠ n in atTop, prob (weights D (-α) n)
      (fun S => ¬ lower D (targets α n) S) ≤ ε := by
  by_cases he : D = 4
  · exact Eventually.of_forall fun _ => by simpa [prob,lower,he] using hε.le
  have hD := h.degree
  have hd : 4 ≤ D-1 := by omega
  have ht : exponent D (-α) (D-1+1) < 0 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact h.small_degree
  have hm := count_many h.early hd ht h.pos h.many_lower (fun n => 2*targets α n) (by
    intro n
    push_cast
    exact mul_le_mul_of_nonneg_left (targets_le α n) (by norm_num))
  filter_upwards [hm.eventually_const_le (sub_lt_self 1 hε)] with n hn
  rw [prob_not (weights_sum _ _ _)]
  exact sub_le_comm.mpr (hn.trans (prob_mono (weights_nonneg _ _ _)
    fun _ hs => Or.inr hs))

lemma late_good (h : Bounds D α) :
    Tendsto (fun n => prob (weights D (3*α/2) n) (hubs D (targets α n))) atTop (𝓝 1) := by
  refine count_many h.late h.degree h.cap h.pos h.many_late _ ?_
  intro n
  exact (targets_le α n).trans (le_mul_of_one_le_left (by positivity) (by norm_num))


end

end CliqueSubdivisions.GrowingPivot.Bracket
