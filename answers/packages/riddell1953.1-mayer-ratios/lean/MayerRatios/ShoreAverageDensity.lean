module

public import MayerRatios.ShoreAverageCrossing

@[expose] public section

namespace MayerRatios.Shore.Averaging

open Filter Topology MeasureTheory Physical
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A B D E : Set (Space d)}

variable {g h : Space d → ℝ} {M : ℝ}

/-- Mass retained after translating by x and imposing the box again. -/
def retained (D : Set (Space d)) (h : Space d → ℝ) (x : Space d) :=
  ∫ a in D, D.indicator h (x+a)

private lemma retained_const (hd : MeasurableSet D) (x : Space d) (M : ℝ) :
    retained D (fun _ => M) x = M * Box.overlap D (fun _ : Unit => x) := by
  rw [retained,← integral_indicator hd,Box.overlap,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [inside,Fintype.prod_option,Fintype.prod_unique,Test.translate,pinned,Option.elim,
    zero_add]
  by_cases ha : a ∈ D <;> by_cases ha' : x+a ∈ D <;> simp [ha,ha']

private lemma retained_upper (hd : MeasurableSet D) (hv : volume D ≠ ⊤)
    (hm : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ M) (x : Space d) :
    retained D h x ≤ ∫ a in D, h a := by
  have hi := (integrable_indicator_iff hd).mpr (integrable_on hm hb hv)
  have hu := setIntegral_le_integral (s := D) (hi.comp_add_left x)
    (Eventually.of_forall fun a => Set.indicator_nonneg (fun t _ => (hb t).1) (x+a))
  rw [integral_add_left_eq_self (μ := volume),integral_indicator hd] at hu
  exact hu

private lemma retained_lower (hd : MeasurableSet D) (hv : volume D ≠ ⊤)
    (hm : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ M) (x : Space d) :
    (∫ a in D, h a) + M * Box.overlap D (fun _ : Unit => x) - volume.real D * M ≤
      retained D h x := by
  have hu := retained_upper (h := fun y => M - h y) hd hv (measurable_const.sub hm)
    (M := M) (fun t => ⟨sub_nonneg.mpr (hb t).2,sub_le_self _ (hb t).1⟩) x
  have hi := integrable_on hm hb hv
  have hc : IntegrableOn (fun _ : Space d => M) D := integrableOn_const hv
  have hc' := ((integrable_indicator_iff hd).mpr hc).comp_add_left x
  have hi' := ((integrable_indicator_iff hd).mpr hi).comp_add_left x
  rw [retained,Set.indicator_sub,integral_sub hc'.integrableOn hi'.integrableOn,
    integral_sub hc hi,setIntegral_const,smul_eq_mul] at hu
  rw [← retained_const hd]
  unfold retained
  linarith only [hu]

variable {H : ℕ → Space d → ℝ} {L : ℝ}

/-- A uniformly bounded density on cubes with a prescribed limiting mean. -/
structure Means (H : ℕ → Space d → ℝ) (M L : ℝ) : Prop where
  meas : ∀ N, Measurable (H N)
  range : ∀ N x, 0 ≤ H N x ∧ H N x ≤ M
  limit : Tendsto (fun N : ℕ => (∫ a in cube d N, H N a) / (N:ℝ)^d) atTop (𝓝 L)

lemma Means.translated (hH : Means H M L) (x : Space d) :
    Tendsto (fun N : ℕ => retained (cube d N) (H N) x / (N:ℝ)^d) atTop (𝓝 L) := by
  have he := (hH.limit.add ((Box.coverage (fun _ : Unit => x)).const_mul M)).sub_const M
  rw [mul_one,add_sub_cancel_right] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he hH.limit ?_
    (Eventually.of_forall fun N => div_le_div_of_nonneg_right
      (retained_upper measurableSet_Icc (Box.cubeFinite _ _) (hH.meas N) (hH.range N) x)
      (by positivity))
  filter_upwards [eventually_gt_atTop 0] with N hn
  have h := div_le_div_of_nonneg_right (retained_lower (D := cube d N) measurableSet_Icc
    (Box.cubeFinite d N) (hH.meas N) (hH.range N) x) (show 0 ≤ (N:ℝ)^d by positivity)
  rw [Box.cubeVolume,sub_div,add_div,mul_div_assoc M _ _,mul_comm _ M,
    mul_div_assoc M _ _,div_self (by positivity : (N:ℝ)^d ≠ 0),mul_one] at h
  exact h

lemma mean_range (hd : MeasurableSet D) (hv : volume D ≠ ⊤)
    (hm : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ M) (x : Space d) :
    0 ≤ retained D h x / volume.real D ∧ retained D h x / volume.real D ≤ M := by
  have hm₀ := (hb x).1.trans (hb x).2
  refine ⟨div_nonneg (integral_nonneg fun a => Set.indicator_nonneg
    (fun t _ => (hb t).1) (x+a)) (by positivity),?_⟩
  have ht := (retained_upper hd hv hm hb x).trans
    (integral_mono (integrable_on hm hb hv)
      (integrableOn_const (C := M) hv) (fun t => (hb t).2))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at ht
  refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ volume.real D)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hm₀ (div_self_le_one _)

lemma Means.weighted (hH : Means H M L) (hg : Measurable g)
    (hi : Integrable g) :
    Tendsto (fun N : ℕ => ∫ x, g x * (retained (cube d N) (H N) x / (N:ℝ)^d))
      atTop (𝓝 ((∫ x, g x) * L)) := by
  rw [← integral_mul_const L g]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * M)
    ?_ (hi.norm.mul_const M) ?_ (Eventually.of_forall fun x =>
      (hH.translated x).const_mul (g x))
  · intro N
    have hm : Measurable (fun q : Space d × Space d =>
        (cube d N).indicator (H N) (q.1+q.2)) :=
      ((hH.meas N).indicator measurableSet_Icc).comp (measurable_fst.add measurable_snd)
    have hr : Measurable (retained (cube d N) (H N)) :=
      (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cube d N))).measurable
    exact (hg.mul (hr.div_const _)).aestronglyMeasurable
  intro N
  refine Eventually.of_forall fun x => ?_
  have h := mean_range (D := cube d N) measurableSet_Icc (Box.cubeFinite d N)
    (hH.meas N) (hH.range N) x
  rw [Box.cubeVolume] at h
  rw [norm_mul,Real.norm_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)

private lemma pair_int (hd : MeasurableSet D) (hv : volume D ≠ ⊤)
    (hm : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ M)
    (hg : Measurable g) (hi : Integrable g) :
    Integrable (Function.uncurry (fun x a => g x * D.indicator h (x+a)))
      (volume.prod (volume.restrict D)) := by
  have hM := (hb 0).1.trans (hb 0).2
  have hc : Integrable (fun _ => M) (volume.restrict D) := integrableOn_const hv
  have hk : Measurable (fun q : Space d × Space d => g q.1 * D.indicator h (q.1+q.2)) :=
    (hg.comp measurable_fst).mul ((hm.indicator hd).comp (measurable_fst.add measurable_snd))
  refine (hi.mul_prod hc).mono hk.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  dsimp only [Function.uncurry]
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hM]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun t _ => (hb t).1) _)]
  exact (Set.indicator_le_self' (fun t _ => (hb t).1) _).trans (hb _).2

/-- The mean against a fixed integrable test is unchanged by imposing the cube on both
points of a translated pair. -/
lemma Means.average (hH : Means H M L) (hg : Measurable g) (hi : Integrable g) :
    Tendsto (fun N : ℕ => (∫ a in cube d N, ∫ x, g x * (cube d N).indicator (H N) (x+a)) /
      (N:ℝ)^d) atTop (𝓝 ((∫ x, g x) * L)) := by
  refine (hH.weighted hg hi).congr fun N => ?_
  rw [← integral_integral_swap (pair_int (D := cube d N) measurableSet_Icc
    (Box.cubeFinite d N) (hH.meas N) (hH.range N) hg hi),← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_const_mul,retained,mul_div_assoc]

private lemma region_pair (ha : MeasurableSet A) (hd : MeasurableSet D)
    (h : Space d → ℝ) (a : Space d) :
    (∫ x, A.indicator (fun _ => (1:ℝ)) x * D.indicator h (x+a)) =
      ∫ x in shift A a ∩ D, h x := by
  rw [← setIntegral_indicator hd,shift_integral ha,← integral_indicator ha]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [add_comm x a]
  by_cases hx : x ∈ A <;> simp [hx]

lemma Means.bulk_le (hH : Means H M L) (ha : MeasurableSet A)
    (hv : volume A ≠ ⊤) {K : ℝ}
    (hb : ∀ N (a : Space d), (∫ x in shift A a ∩ cube d N, H N x) ≤ K) :
    volume.real A * L ≤ K := by
  let g := A.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator ha
  have hi : Integrable g := (integrable_indicator_iff ha).mpr (integrableOn_const hv)
  have hg' : (∫ x, g x) = volume.real A := integral_indicator_one ha
  rw [← hg']
  apply le_of_tendsto (hH.average hg hi)
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hfi := pair_int (D := cube d N) measurableSet_Icc (Box.cubeFinite d N)
    (hH.meas N) (hH.range N) hg hi
  have hu := integral_mono hfi.integral_prod_right
    (integrableOn_const (C := K) (Box.cubeFinite d N))
    (fun a => (region_pair ha (D := cube d N) measurableSet_Icc _ a).le.trans (hb N a))
  rw [setIntegral_const,Box.cubeVolume,smul_eq_mul,mul_comm] at hu
  exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)^d)).mpr hu

private lemma mass_pair (hf : Repulsive f) (hd : MeasurableSet D) (a : Space d) :
    (∫ x, f x * D.indicator (fun _ => (1:ℝ)) (x+a)) = ∫ x in D, f (a-x) := by
  rw [← integral_indicator hd,
    ← integral_add_right_eq_self (D.indicator (fun x => f (a-x))) a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x+a ∈ D <;> simp [hx,hf.even]

lemma mean_interaction (hf : Repulsive f) :
    Tendsto (fun N : ℕ => crossing f (cube d N) (cube d N) / (N:ℝ)^d)
      atTop (𝓝 (mass f)) := by
  have hH : Means (d := d) (fun _ _ => 1) 1 1 := by
    refine ⟨fun _ => measurable_const,fun _ _ => ⟨zero_le_one,le_rfl⟩,?_⟩
    refine (tendsto_const_nhds (x := (1:ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [setIntegral_const,Box.cubeVolume,smul_eq_mul,mul_one,div_self (by positivity)]
  have hl := hH.average hf.meas hf.integrable
  rw [mul_one] at hl
  exact hl.congr fun N => congrArg (fun x => x / (N:ℝ)^d)
    (integral_congr_ae (Eventually.of_forall (mass_pair hf (D := cube d N) measurableSet_Icc)))

end
end MayerRatios.Shore.Averaging
