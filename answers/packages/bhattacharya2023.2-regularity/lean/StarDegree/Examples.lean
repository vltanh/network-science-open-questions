module

public import StarDegree.Rigidity

@[expose] public section
open MeasureTheory Filter Set Function Topology
open scoped Classical
noncomputable section

namespace StarDegree

/-- The ratio equation has a zero between two and the exponent. See `lem:root`. -/
theorem crossing (p : ℕ) (hp : 4 ≤ p) :
    ∃ z : ℝ, 2 < z ∧ z < p ∧ boundary p z = 0 := by
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have id (z : ℝ) : boundary p z = z^(p-1)*(z-p) + p*z - 1 := by
    have hpw : z ^ p = z ^ (p-1) * z := by
      conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ]
    unfold boundary
    rw [hpw]
    ring
  have h2 : boundary p 2 < 0 := by
    have h8 : (8 : ℝ) ≤ 2^(p-1) := calc
      _ = (2 : ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [id]
    nlinarith
  have hj : 0 < boundary p p := by rw [id]; nlinarith
  have hc : Continuous (boundary p) := by unfold boundary; fun_prop
  obtain ⟨z, hz, he⟩ := intermediate_value_Ioo (show (2 : ℝ) ≤ p by linarith)
    hc.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨h2, hj⟩)
  exact ⟨z, hz.1, hz.2, he⟩

/-- The bipartite threshold kernel is symmetric and measurable. See `lem:kernel`. -/
theorem splitKernel (a : ℝ) :
    KernelOK unitMeasure (StarDegree.split a) ∧
    ∀ x y, StarDegree.split a x y = StarDegree.split a y x := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Measurable.aestronglyMeasurable
    unfold uncurry StarDegree.split
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        measurable_const measurable_const)
      (Measurable.ite (measurableSet_le measurable_snd measurable_const)
        measurable_const measurable_const)
  · filter_upwards with z
    unfold StarDegree.split
    split_ifs <;> norm_num [mem_Icc]
  · intro x y
    unfold StarDegree.split
    split_ifs <;> first | rfl | linarith

private lemma leftSize {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    unitMeasure.real (Iic a) = a := by
  rw [unitMeasure, measureReal_restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    inf_eq_right.mpr hb.le, Real.volume_real_Ioc, sub_zero, max_eq_left ha.le]

private lemma rightSize {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    unitMeasure.real (Ioi a) = 1-a := by
  rw [unitMeasure, measureReal_restrict_apply measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
    max_eq_right ha.le, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hb.le)]

/-- The classes have the degree of the opposite class. See `lem:degrees`. -/
theorem splitDegree {a : ℝ} (ha : 0 < a) (hb : a < 1) (x : ℝ) :
    degree unitMeasure (StarDegree.split a) x = if x ≤ a then 1 - a else a := by
  unfold degree
  by_cases h : x ≤ a
  · have he : StarDegree.split a x = (Ioi a).indicator (fun _ => (1:ℝ)) := by
      ext y
      simp [StarDegree.split, h, Set.indicator]
    rw [he, integral_indicator measurableSet_Ioi, setIntegral_const, rightSize ha hb]
    simp [h]
  · have he : StarDegree.split a x = (Iic a).indicator (fun _ => (1:ℝ)) := by
      ext y
      simp [StarDegree.split, h, Set.indicator]
    rw [he, integral_indicator measurableSet_Iic, setIntegral_const, leftSize ha hb]
    simp [h]

/-- Unequal positive class sizes give nonconstant degree. See `lem:varies`. -/
theorem splitVaries {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) :
    ¬Flat unitMeasure (degree unitMeasure (StarDegree.split a)) := by
  rintro ⟨d, h⟩
  have hu : a < 1 := by linarith
  have nec (s : Set ℝ) (pos : 0 < unitMeasure.real s) :
      ∃ x ∈ s, degree unitMeasure (StarDegree.split a) x = d := by
    by_contra! hn
    have hz := measure_mono_null (show s ⊆
      {x | ¬ degree unitMeasure (StarDegree.split a) x = d} from hn) (ae_iff.mp h)
    simp [measureReal_def, hz] at pos
  obtain ⟨x, hx, he⟩ := nec (Iic a) (by rw [leftSize ha hu]; exact ha)
  obtain ⟨y, hy, hy'⟩ := nec (Ioi a) (by rw [rightSize ha hu]; linarith)
  rw [splitDegree ha hu, ite_eq_left (mem_Iic.mp hx)] at he
  rw [splitDegree ha hu, ite_eq_right (not_le.mpr (mem_Ioi.mp hy))] at hy'
  linarith

/-- Every adjacent vertex lies in the opposite class. See `lem:profiles`. -/
theorem splitProfile (p : ℕ) {a : ℝ} (ha : 0 < a) (hb : a < 1) (x : ℝ) :
    profile unitMeasure (StarDegree.split a) p x =
      if x ≤ a then (1-a)^p + p * ((1-a) * a^(p-1))
      else a^p + p * (a * (1-a)^(p-1)) := by
  let f := StarDegree.split a
  let t := if x ≤ a then a else 1 - a
  have eq : (fun y => f x y * degree unitMeasure f y ^ (p-1)) =
      fun y => f x y * t ^ (p-1) := by
    ext y
    dsimp [f, t]
    rw [splitDegree ha hb y]
    unfold StarDegree.split
    split_ifs <;> first | rfl | linarith
  unfold profile
  rw [eq, integral_mul_const]
  change degree unitMeasure f x ^ p + p * (degree unitMeasure f x * t ^ (p-1)) = _
  dsimp [t, f]
  rw [splitDegree ha hb x]
  split <;> rfl

/-- Larger stars have nonregular symmetric examples on the unit interval. See `thm:witness`. -/
theorem witness (p : ℕ) (hp : 4 ≤ p) :
    ∃ W : ℝ → ℝ → ℝ, KernelOK unitMeasure W ∧ (∀ x y, W x y = W y x) ∧
      Flat unitMeasure (profile unitMeasure W p) ∧ ¬Flat unitMeasure (degree unitMeasure W) := by
  obtain ⟨z, hz, _, he⟩ := crossing p hp
  let a := 1 / (1 + z)
  have ha : 0 < a := by dsimp [a]; exact one_div_pos.mpr (by linarith)
  have hb : a < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hc : 1 - a = a * z := by
    have hne : 1 + z ≠ 0 := by linarith
    dsimp [a]
    field_simp
    ring
  refine ⟨StarDegree.split a, (splitKernel a).1, (splitKernel a).2, ?_, splitVaries ha hb⟩
  refine ⟨a^p + p * (a * (1-a)^(p-1)), ?_⟩
  filter_upwards with x
  rw [splitProfile p ha (by linarith)]
  split
  · rw [hc, mul_pow, mul_pow]
    have pa : a ^ p = a^(p-1) * a := by
      conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ]
    unfold boundary at he
    rw [pa]
    linear_combination a ^ (p-1) * a * he
  · rfl

/-- Star regularity forces degree regularity precisely through three leaves. See `thm:cutoff`. -/
theorem classification (p : ℕ) (hp : 2 ≤ p) :
    (∀ W : ℝ → ℝ → ℝ, KernelOK unitMeasure W → (∀ x y, W x y = W y x) →
      Flat unitMeasure (profile unitMeasure W p) → Flat unitMeasure (degree unitMeasure W)) ↔
      p ≤ 3 := by
  constructor
  · intro hall
    by_contra! h
    obtain ⟨W, hw, hs, hf, hn⟩ := witness p (by omega)
    exact hn (hall W hw hs hf)
  · intro hk W hw _ hf
    let _ : IsProbabilityMeasure unitMeasure :=
      ⟨by rw [unitMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
    · exact (twoStar hw).mp hf
    · exact (threeStar hw).mp hf

end StarDegree
