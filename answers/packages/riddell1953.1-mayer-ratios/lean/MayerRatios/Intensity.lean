module

public import MayerRatios.Insertion
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

private lemma telescope (r a : ι → ℝ) (s : Finset ι) (ha : Set.InjOn a ↑s) :
    (∑ i ∈ s, r i * ∏ j ∈ s, if a i < a j then 1 - r j else 1) =
      1 - ∏ i ∈ s, (1 - r i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hmin⟩ := exists_min_image s a h
    have hi' := ih (s.erase i) (erase_ssubset hi) (ha.mono (coe_subset.mpr (erase_subset _ _)))
    have h₀ : (∏ j ∈ s, if a i < a j then 1-r j else 1) = ∏ j ∈ s.erase i, (1-r j) := by
      rw [← mul_prod_erase _ _ hi,ite_eq_right (lt_irrefl _),one_mul]
      refine prod_congr rfl fun j hj => ite_eq_left ?_
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (hmin j hj) (fun eq => hne (ha hj hi eq.symm))
    have h₁ (j : ι) (hj : j ∈ s.erase i) :
        (∏ l ∈ s, if a j < a l then 1-r l else 1) =
          ∏ l ∈ s.erase i, if a j < a l then 1-r l else 1 := by
      rw [← mul_prod_erase _ _ hi, ite_eq_right (not_lt.mpr (hmin j (mem_erase.mp hj).2)),one_mul]
    rw [← add_sum_erase _ _ hi,h₀,← mul_prod_erase s (fun j => 1-r j) hi]
    have h₂ := sum_congr rfl fun j hj => congrArg (r j * ·) (h₁ j hj)
    rw [h₂,hi']
    ring

variable [Fintype ι]

/-- Earlier potential parents of a prospective leaf must all miss it. -/
def miss (t : Tree ι) (f : Space d → ℝ) (z : ι → Draw d) (p : Option ι) (x : Space d) :=
  ∏ q : Option ι, if t.level q = t.level p ∧ tag z p < tag z q then
    1-f (x-t.point z q) else 1

lemma miss_range (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (p : Option ι)
    (x : Space d) : 0 ≤ t.miss f z p x ∧ t.miss f z p x ≤ 1 := by
  unfold miss
  have g (q : Option ι) :
      0 ≤ (if t.level q = t.level p ∧ tag z p < tag z q then 1-f (x-t.point z q) else 1) ∧
      (if t.level q = t.level p ∧ tag z p < tag z q then 1-f (x-t.point z q) else 1) ≤ 1 := by
    split
    · exact ⟨sub_nonneg.mpr (hf.le_one _),sub_le_self _ (hf.nonneg _)⟩
    norm_num
  exact ⟨prod_nonneg fun q _ => (g q).1,prod_le_one₀ (fun q _ => (g q).1)
    fun q _ => (g q).2⟩

lemma miss_meas (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (p : Option ι) :
    Measurable (t.miss f z p) := by
  unfold miss
  refine Finset.measurable_prod _ fun q _ => ?_
  by_cases h : t.level q = t.level p ∧ tag z p < tag z q
  · simp only [h]
    exact measurable_const.sub (hf.meas.comp (measurable_id.sub measurable_const))
  simp only [h,ite_false]
  exact measurable_const

lemma factor_le_miss (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (p : Option ι)
    (w : Draw d) : t.insertFactor f z p w ≤ t.miss f z p (t.point z p+w.1) := by
  have u : ¬ (t.level none = t.level p ∧ tag z p < tag z none) := by
    cases p with
    | none => simp
    | some i => exact fun h => (t.depth_pos i).ne h.1
  rw [miss,Fintype.prod_option,ite_eq_right u,one_mul]
  have g := (t.attach p).pair_range hf (extend z w)
  refine prod_le_prod₀ (fun i _ => mul_nonneg (g _ _).1 (g _ _).1) fun i _ =>
    (mul_le_of_le_one_right (g _ _).1 (g _ _).2).trans ?_
  split
  · next h =>
      have h₁ : t.depth i = t.level p := h.1
      have h₂ : tag z p < (z i).2 := h.2
      simp [pair,h₁,h₂]
  exact (g _ _).2

private lemma distinct (t : Tree ι) (z : ι → Draw d) (hw : t.weight f z ≠ 0)
    (p q : Option ι) (h : t.level p = t.level q) (he : tag z p = tag z q) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some j => exact ((t.depth_pos j).ne h).elim
  | some i =>
    cases q with
    | none => exact ((t.depth_pos i).ne' h).elim
    | some j =>
      by_contra hh
      apply hw
      refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
      exact ite_eq_left ⟨fun e => hh (congrArg some e),h,he⟩

lemma parent_sum (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (hw : t.weight f z ≠ 0)
    (l : ℕ) (x : Space d) :
    ∑ p ∈ univ.filter (fun p => t.level p = l), f (x-t.point z p) * t.miss f z p x ≤ 1 := by
  let s := univ.filter (fun p => t.level p = l)
  let r := fun p => f (x-t.point z p)
  have ht : Set.InjOn (tag z) ↑s := fun p hp q hq =>
    distinct t z hw p q ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have he (p : Option ι) (hp : p ∈ s) :
      t.miss f z p x = ∏ q ∈ s, if tag z p < tag z q then 1-r q else 1 := by
    unfold s miss
    rw [prod_filter]
    refine prod_congr rfl fun q _ => ?_
    simp only [(mem_filter.mp hp).2,ite_and,r]
  refine le_trans (le_of_eq (sum_congr rfl fun p hp =>
    congrArg (f (x - t.point z p) * ·) (he p hp))) ?_
  rw [telescope r _ s ht]
  exact sub_le_self _ (prod_nonneg fun p _ => sub_nonneg.mpr (hf.le_one _))


omit [Fintype ι] in
lemma displacement (hf : Repulsive f) (p : Space d) (g : Space d → ℝ) :
    (∫ w, g (p+w.1) ∂draw f) =
      (∫ x, f (x-p) * g x) / mass f := by
  have hp : 0 < mass f := hf.pos
  have hm : Measurable (fun x => ENNReal.ofReal (f x / mass f)) :=
    (hf.meas.div_const _).ennreal_ofReal
  have : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (f x / mass f))) := by
    rw [isProbabilityMeasure_iff,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrable.div_const _)
        (Eventually.of_forall fun u => div_nonneg (hf.nonneg _) hp.le),integral_div]
    rw [show ∫ u, f u = mass f from rfl,div_self hp.ne',ENNReal.ofReal_one]
  rw [draw,integral_fun_fst (fun u => g (p+u)),integral_withDensity_eq_integral_toReal_smul
    hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_add_left_eq_self (fun x => f (x-p)*g x) p, ← integral_div]
  simp only [measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
    ENNReal.ofReal_one,ENNReal.toReal_one,one_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul,ENNReal.toReal_ofReal (div_nonneg (hf.nonneg _) hp.le),add_sub_cancel_left]
  ring

lemma unit_int {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Measurable g) (h : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_of_nonneg (h x).1]
    exact (h x).2)

lemma unit_mul {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a*b ∧ a*b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

lemma factor_int (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (p : Option ι) :
    Integrable (t.insertFactor f z p) (draw f) := by
  have := draw_prob hf
  exact unit_int (t.factor_meas hf p measurable_const measurable_id) (t.factor_range hf z p)

lemma local_bound (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (hw : t.weight f z ≠ 0)
    (l : ℕ) (v : Space d) :
    ∑ q ∈ univ.filter (fun q => t.level q = l),
      ∫ y, t.insertFactor f z q y * f (v-(t.point z q + y.1)) ∂draw f ≤ 1 := by
  have := draw_prob hf
  let s := univ.filter (fun q => t.level q = l)
  let g := fun q x => t.miss f z q x * f (v-x)
  let h := fun q x => f (x-t.point z q) * g q x
  have gmeas (q : Option ι) : Measurable (g q) :=
    (t.miss_meas hf z q).mul (hf.meas.comp (measurable_const.sub measurable_id))
  have gr (q : Option ι) (x : Space d) : 0 ≤ g q x ∧ g q x ≤ 1 :=
    unit_mul (t.miss_range hf z q x) ⟨hf.nonneg _,hf.le_one _⟩
  have hi (q : Option ι) : Integrable (h q) := by
    refine (hf.integrable.comp_sub_left v).mono'
      ((hf.meas.comp (measurable_id.sub measurable_const)).mul (gmeas q)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    change ‖f (x-t.point z q)*g q x‖ ≤ f (v-x)
    rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg _) (gr q x).1)]
    exact (mul_le_of_le_one_left (gr q x).1 (hf.le_one _)).trans
      (mul_le_of_le_one_left (hf.nonneg _) (t.miss_range hf z q x).2)
  have b : (∫ x, ∑ q ∈ s, h q x) ≤ mass f := by
    rw [mass,← integral_sub_left_eq_self f volume v]
    apply integral_mono (integrable_finsetSum _ fun q _ => hi q) (hf.integrable.comp_sub_left v)
    intro x
    unfold h g
    simp only [← mul_assoc,← sum_mul]
    exact mul_le_of_le_one_left (hf.nonneg _) (t.parent_sum hf z hw l x)
  refine le_trans (b := ∑ q ∈ s, (∫ x, h q x) / mass f) (sum_le_sum fun q _ => ?_) ?_
  · unfold h
    rw [← displacement hf _ (g q)]
    apply integral_mono
    · apply unit_int
      · exact (t.factor_meas hf q measurable_const measurable_id).mul (hf.meas.comp
          (measurable_const.sub (measurable_const.add measurable_fst)))
      exact fun y => unit_mul (t.factor_range hf z q y) ⟨hf.nonneg _,hf.le_one _⟩
    · exact unit_int ((gmeas q).comp (measurable_const.add measurable_fst)) fun _ => gr _ _
    exact fun y => mul_le_mul_of_nonneg_right (t.factor_le_miss hf z q y) (hf.nonneg _)
  rw [← sum_div, ← integral_finsetSum s fun q _ => hi q]
  exact (div_le_one (show 0 < mass f from hf.pos)).mpr b


/-- The second leaf can conflict with the first only on its own or a neighboring level. -/
lemma clash_bound (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (hw : t.weight f z ≠ 0)
    (p : Option ι) (w : Draw d) :
    ∑ q, ∫ y, t.insertFactor f z q y * t.clash f z p q w y ∂draw f ≤ 3 := by
  let levels := Finset.Icc (t.level p-1) (t.level p+1)
  let v := t.point z p + w.1
  let i := fun q => ∫ y, t.insertFactor f z q y * f (v-(t.point z q + y.1)) ∂draw f
  have b := sum_le_sum (s := levels) fun l _ => t.local_bound hf z hw l v
  refine le_trans (le_of_eq ?_) (b.trans ?_)
  · simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : t.level p ≤ t.level q + 1 ∧ t.level q ≤ t.level p + 1
    · have hq : t.level q ∈ levels := mem_Icc.mpr (by omega)
      simp [clash,h,v,hq]
    have hq : t.level q ∉ levels := fun e => by have := mem_Icc.mp e; omega
    simp [clash,h,hq]
  simp only [sum_const,levels,Nat.card_Icc,nsmul_eq_mul,mul_one]
  norm_cast
  omega

end
end MayerRatios.Tree
