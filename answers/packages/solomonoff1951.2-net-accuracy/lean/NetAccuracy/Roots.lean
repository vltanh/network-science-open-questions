module

public import NetAccuracy.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive root and the limiting prediction. -/

public section

namespace NetAccuracy

open Real Filter Topology

variable {n : ℕ} {a r x y : ℝ}

private lemma root_order (ha : 0 < a) (hx : 0 < x) (hxy : x < y)
    (he : x = 1 - exp (-a*x)) : 1 - exp (-a*y) < y := by
  have h := ratio ha hx hxy
  rw [← he, mul_comm y] at h
  exact (mul_lt_mul_iff_right₀ hx).mp h

/-- The curve has exactly one positive fixed point for each supercritical density. -/
theorem root (ha : 1 < a) : ∃! r : ℝ, 0 < r ∧ r = 1 - exp (-a*r) := by
  let z := (a-1)/(2*a)
  have ha' : 0 < a := by linarith
  have hz : 0 < z := div_pos (by linarith) (by positivity)
  have hz' : z < 1 := (div_lt_one (by positivity : (0 : ℝ) < 2*a)).mpr (by linarith)
  have h1 : z < 1 - exp (-a*z) := by
    rw [lt_sub_comm, neg_mul, exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    apply lt_of_lt_of_le _
      (mul_le_mul_of_nonneg_left (add_one_le_exp (a*z)) (sub_nonneg.mpr hz'.le))
    have he : 2*a*z = a-1 := by unfold z; field_simp
    have hg := mul_pos (sub_pos.mpr ha) hz
    nlinarith [congrArg (fun u : ℝ => u*z) he]
  let f := fun u : ℝ => u - (1-exp (-a*u))
  have hf : Continuous f := by unfold f; fun_prop
  have hh : (0 : ℝ) ∈ Set.Icc (f z) (f 1) := by
    unfold f
    exact ⟨sub_nonpos.mpr h1.le, by linarith [exp_pos (-a*1)]⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hz'.le hf.continuousOn hh
  have hp := hz.trans_le hu.1
  have he' : u = 1-exp (-a*u) := sub_eq_zero.mp he
  refine ⟨u, ⟨hp, he'⟩, ?_⟩
  rintro v ⟨hv, he''⟩
  rcases lt_trichotomy v u with h | h | h
  · exact False.elim ((root_order ha' hv h he'').ne he'.symm)
  · exact h
  exact False.elim ((root_order ha' hp h he').ne he''.symm)

variable [NeZero n]

private lemma ratio_finite (ha : 0 < a) (hx : 0 < x) (hxy : x < y) :
    x * update n a y < y * update n a x := by
  have hp : 0 < -log (avoid n) * a :=
    mul_pos (neg_pos.mpr (log_neg avoid_pos (avoid_lt_one _))) ha
  have he := ratio hp hx hxy
  simp only [neg_mul, neg_neg, mul_assoc] at he
  unfold update
  linarith [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- At positive density the scalar recursion has one positive fixed point. -/
theorem prediction_root (n : ℕ) [NeZero n] (ha : 0 < a) :
    ∃! r : ℝ, 1 ≤ r ∧ update n a r = r := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let f := fun z => z - update n a z
  have hf : Continuous f := by unfold f update; fun_prop
  have hg : (0 : ℝ) ∈ Set.Icc (f 1) (f (n+1)) := by
    have h := exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (log_neg (avoid_pos (n := n)) (avoid_lt_one _)) ha)
    unfold f update
    constructor
    · rw [mul_one]
      nlinarith
    linarith [mul_pos hn (exp_pos (log (avoid n) * (a*(n+1))))]
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ n+1)
    hf.continuousOn hg
  have he' : update n a v = v := (sub_eq_zero.mp he).symm
  refine ⟨v, ⟨hv.1, he'⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  rcases lt_trichotomy w v with h | h | h
  · have ht := ratio_finite (n := n) ha (zero_lt_one.trans_le hw) h
    rw [he', hw'] at ht
    linarith
  · exact h
  have ht := ratio_finite (n := n) ha (zero_lt_one.trans_le hv.1) h
  rw [he', hw'] at ht
  linarith

private lemma lower_prediction (hx : 0 < x) (ha : 0 < a)
    (h : x < 1-exp (-a*x)) : x*((n : ℝ)+1) < update n a (x*(n+1)) := by
  have hp : (0 : ℝ) < n+1 := by positivity
  have hg : exp (log (avoid n)*(a*(x*(n+1)))) ≤ exp (-a*x) := by
    apply Real.exp_le_exp.mpr
    have he := Real.log_le_sub_one_of_pos (avoid_pos (n := n))
    rw [show avoid n - 1 = -1/((n : ℝ)+1) by unfold avoid; field_simp; ring] at he
    exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ a*(x*(n+1)))).trans_eq
      (by field_simp)
  unfold update
  have hh := mul_lt_mul_of_pos_right h hp
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n), exp_pos (-a*x)]

/-- The finite positive fixed points converge to the positive branch. -/
theorem prediction_limit (A P : ℕ → ℝ) (ha : 1 < a) (hr : 0 < r)
    (he : r = 1-exp (-a*r)) (hd : Tendsto A atTop (𝓝 a))
    (hp : ∀ i, 1 ≤ P i) (h : ∀ i, update (i+1) (A i) (P i) = P i) :
    Tendsto (fun i => P i / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 r) := by
  have ha' : 0 < a := by linarith
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨x, hx, hxr⟩ := exists_between (max_lt hb hr)
    obtain ⟨hbx,hxp⟩ := max_lt_iff.mp hx
    have ht := ratio ha' hxp hxr
    rw [← he, mul_comm x] at ht
    have hs := (mul_lt_mul_iff_right₀ hr).mp ht
    have hw := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (continuous_exp.continuousAt.tendsto.comp (hd.neg.mul_const x))
    filter_upwards [hd.eventually_const_lt ha', hw.eventually_const_lt hs] with i hi hq
    have hw' := lower_prediction (n := i+1) hxp hi hq
    apply hbx.trans_le
    rw [le_div_iff₀ (show (0 : ℝ) < ((i+1 : ℕ) : ℝ)+1 from size_pos i)]
    by_contra! hlt
    have hratio := ratio_finite (n := i+1) hi (zero_lt_one.trans_le (hp i)) hlt
    rw [h i] at hratio
    linarith [mul_lt_mul_of_pos_left hw' (zero_lt_one.trans_le (hp i))]
  intro b hb
  obtain ⟨x, hrx, hxb⟩ := exists_between hb
  have hx := hr.trans hrx
  have ht : 1-x < exp (-a*x) := by linarith [root_order ha' hr hrx he]
  have hw := avoid_top.mul (continuous_exp.continuousAt.tendsto.comp
    ((hd.div avoid_top one_ne_zero).neg.mul_const x))
  simp only [div_one, one_mul, Function.comp_def] at hw
  filter_upwards [hd.eventually_const_lt ha', hw.eventually_const_lt ht] with i hi hq
  apply lt_of_le_of_lt _ hxb
  rw [div_le_iff₀ (show (0 : ℝ) < ((i+1 : ℕ) : ℝ)+1 from size_pos i)]
  by_contra! hlt
  have hratio := ratio_finite (n := i+1) hi (mul_pos hx (show (0 : ℝ) < ((i+1 : ℕ) : ℝ)+1 from size_pos i)) hlt
  rw [h i] at hratio
  have hu := update_bound (n := i+1) hi.le hx hq.le
  linarith [mul_le_mul_of_nonneg_left hu (zero_lt_one.trans_le (hp i)).le]

end NetAccuracy
