module

public import ReceiverTest.RareDoubles

@[expose] public section

namespace ReceiverTest.Rare

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

def jump (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I) - 1

lemma single_double_char (d t : ℝ) (hd : 0 < d) :
    charFun ((poissonMeasure d.toNNReal).map (fun j => (double j:ℝ))) t =
      1 + (prob d 2:ℂ) * jump t := by
  have he : (fun j => phase t (double j)) =
      fun j => 1 + ({2} : Set ℕ).indicator (fun _ => jump t) j := by
    funext j
    by_cases h : j = 2
    · simp [h,phase,double,jump]
    simp [h,phase,double]
  have hi : Integrable (({2} : Set ℕ).indicator (fun _ => jump t)) (poissonMeasure d.toNNReal) :=
    (integrable_const _).indicator MeasurableSet.of_discrete
  rw [phase_map,he,integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ MeasurableSet.of_discrete,Complex.real_smul,
    poissonMeasure_real_singleton,Real.coe_toNNReal _ hd.le]
  rfl

lemma jump_norm (t : ℝ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ‖1+(p:ℂ)*jump t‖ ≤ 1 := by
  have he : 1+(p:ℂ)*jump t =
      ((1-p:ℝ):ℂ) + (p:ℂ)*Complex.exp ((t:ℂ)*Complex.I) := by
    unfold jump
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith

lemma double_char {n : ℕ} {d : ℝ} (hd : 0 < d) (t : ℝ) :
    charFun (((poissonRow n d).map doubleCount).map (fun j : ℕ => (j:ℝ))) t =
      (1 + (prob d 2:ℂ)*jump t)^n := by
  have h := char_product_sum (poissonMeasure d.toNNReal) (fun j => (double j:ℝ))
    (measurable_of_countable _) n 1 t
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  simpa only [Function.comp_def,doubleCount,poissonRow,Nat.cast_sum,div_one,single_double_char d t hd]
    using h

lemma affine_char (μ : Measure ℕ) (a t : ℝ) :
    charFun (μ.map (collisionShift a)) t =
      phase t (1-2*Real.log 2*a) *
        charFun (μ.map (fun j : ℕ => (j:ℝ))) (4*Real.log 2*t) := by
  rw [phase_map,phase_map,← integral_const_mul]
  congr 1
  funext j
  unfold phase collisionShift
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma power_error {n : ℕ} {p a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hu : a ≤ n)
    (t : ℝ) (h : ‖1+(p:ℂ)*jump t‖ ≤ 1) :
    dist ((1+(a:ℂ)*jump t/n)^n) ((1+(p:ℂ)*jump t)^n) ≤
      |a-n*p| * ‖jump t‖ := by
  have hp : 0 < (n:ℝ) := by positivity
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : ‖1+(a:ℂ)*jump t/n‖ ≤ 1 := by
    convert jump_norm t (div_nonneg ha hp.le) ((div_le_one hp).mpr hu) using 2
    push_cast
    ring
  rw [dist_eq_norm]
  refine (pow_distance _ _ he h n).trans_eq ?_
  have hf : (n:ℂ)*((1+(a:ℂ)*jump t/n)-(1+(p:ℂ)*jump t)) =
      ((a-n*p:ℝ):ℂ)*jump t := by
    push_cast
    field_simp
    ring
  have hf' := congrArg norm hf
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at hf'
  exact hf'

lemma jump_power {k : ℕ → ℕ} {p : ℕ → ℝ} {a : ℝ} (hk : Tendsto k atTop atTop)
    (ha : 0 ≤ a) (hp : Tendsto (fun i => k i * p i) atTop (𝓝 a)) (t : ℝ)
    (h : ∀ᶠ i in atTop, ‖1+(p i:ℂ)*jump t‖ ≤ 1) :
    Tendsto (fun i => (1+(p i:ℂ)*jump t)^(k i)) atTop
      (𝓝 (Complex.exp ((a:ℂ)*jump t))) := by
  have hb := ((hp.const_sub a).abs).mul_const ‖jump t‖
  rw [sub_self,abs_zero,zero_mul] at hb
  refine ((Complex.tendsto_one_add_div_pow_exp ((a:ℂ)*jump t)).comp hk).congr_dist ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp hk).eventually (eventually_ge_atTop a),h] with i hn hu hi
  exact power_error hn ha hu t hi

lemma double_rate {k : ℕ → ℕ} {d : ℕ → ℝ} {a : ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hh : Tendsto (fun i => k i * d i^2) atTop (𝓝 a)) :
    Tendsto (fun i => k i * prob (d i) 2) atTop (𝓝 (a/2)) := by
  have h := (hd.neg.rexp.mul hh).div_const 2
  rw [neg_zero,Real.exp_zero,one_mul] at h
  refine h.congr fun i => ?_
  norm_num [prob,Nat.factorial]
  ring

lemma double_limit {k : ℕ → ℕ} {d : ℕ → ℝ} {a : ℝ} (hk : Tendsto k atTop atTop)
    (ha : 0 ≤ a) (hp : ∀ᶠ i in atTop, 0 < d i) (hd : Tendsto d atTop (𝓝 0))
    (hh : Tendsto (fun i => k i * d i^2) atTop (𝓝 a)) (t : ℝ) :
    Tendsto (fun i => charFun (((poissonRow (k i) (d i)).map doubleCount).map
      (fun j : ℕ => (j:ℝ))) t) atTop
      (𝓝 (charFun ((poissonMeasure (a/2).toNNReal).map (fun j : ℕ => (j:ℝ))) t)) := by
  have hn (i) (hi : 0 < d i) : ‖1+(prob (d i) 2:ℂ)*jump t‖ ≤ 1 := by
    rw [← single_double_char _ _ hi]
    exact norm_charFun_le_one t
  have hu : 0 ≤ a/2 := by positivity
  rw [charFun_map_cast_poissonMeasure,Real.coe_toNNReal _ hu]
  refine (jump_power hk hu (double_rate hd hh) t (hp.mono hn)).congr' ?_
  filter_upwards [hp] with i hi
  exact (double_char hi t).symm

lemma collision_char {x : Odds} {b : ℕ → ℝ} {R : CellRows}
    {k : ℕ → ℕ} {a : ℝ} (hc : comparable x b) (hr : cellBounds x b R)
    (hk : Tendsto k atTop atTop) (ha : 0 ≤ a)
    (hh : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 a)) (t : ℝ) :
    Tendsto (fun i => charFun ((aggregate R (k i)).map
      (fun ω => collisionShift a (doubleCount ω.2))) t) atTop
      (𝓝 (charFun ((poissonMeasure (a/2).toNNReal).map (collisionShift a)) t)) := by
  have hp := (hk.eventually (eventually_gt_atTop 0)).mono fun _ hi => degree_pos hc hi
  have h := double_limit hk ha hp (degree_small hc hk hh) hh (4*Real.log 2*t)
  rw [affine_char]
  refine (h.const_mul (phase t (1-2*Real.log 2*a))).congr fun i => ?_
  rw [← affine_char,← (hr.1 (k i)).2.2,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

end

end ReceiverTest.Rare
