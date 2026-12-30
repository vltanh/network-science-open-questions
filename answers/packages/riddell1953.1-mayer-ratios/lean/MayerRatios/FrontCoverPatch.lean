module

public import MayerRatios.FrontCapCluster
public import MayerRatios.FrontCoverMeasure

@[expose] public section

namespace MayerRatios.Front.Cover

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d n : ℕ} {f : Space d → ℝ} {A : Set (Space d)} {L h t : ℝ}

private def density (f : Space d → ℝ) (A : Set (Space d)) (Y : Option (Fin n) → Space d) :=
  (-1:ℝ)^n * Canon.cluster f A Y

private lemma positive (hf : Repulsive f) (Y : Option (Fin n) → Space d) :
    0 ≤ density f A Y := by
  have hp := Test.positive hf Test.unit_gate (fun i : Fin n => Y (some i) - Y none)
  rw [Test.constant,Fintype.card_fin] at hp
  rw [density,Canon.cluster,mul_left_comm]
  exact mul_nonneg (Canon.inside_nonneg _ _) hp

private lemma order (hf : Repulsive f) {D : Set (Space d)} (hs : D ⊆ A)
    (Y : Option (Fin n) → Space d) : density f D Y ≤ density f A Y := by
  have hp := Test.positive hf Test.unit_gate (fun i : Fin n => Y (some i) - Y none)
  rw [Test.constant,Fintype.card_fin] at hp
  unfold density Canon.cluster
  rw [mul_left_comm,mul_left_comm _ (inside A _)]
  apply mul_le_mul_of_nonneg_right _ hp
  apply prod_le_prod₀ (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  intro i _
  by_cases hi : Y i ∈ D
  · simp [hi,hs hi]
  rw [Set.indicator_of_notMem hi]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private lemma density_meas (hf : Repulsive f) (ha : MeasurableSet A) :
    Measurable (density (n := n) f A) :=
  measurable_const.mul ((Box.confined ha).mul ((Box.measurable_kernel hf).comp
    (Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))))

private lemma density_int (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤) :
    Integrable (density (n := n) f A) :=
  (Canon.cluster_int (Fin n) hf ha hv).const_mul _

private lemma density_total (hf : Repulsive f) (A : Set (Space d)) (n : ℕ) :
    (∫ Y : Option (Fin n) → Space d, density f A Y) / (n+1).factorial =
      |clusterCoeff f A (n+1)| := by
  have h := Cap.cluster_sign hf A (n+1)
  rw [pow_succ,mul_neg_one,neg_mul,neg_inj] at h
  rw [← h,clusterCoeff,← mul_div_assoc,← integral_const_mul]
  rfl

/-- Keep only the constraint on the distinguished site when counting patch centres. -/
private def anchored (f : Space d → ℝ) (A : Set (Space d)) (L : ℝ)
    (Y : Option (Fin n) → Space d) (x : Space d) :=
  (closedBall (Y none) L).indicator (fun _ => density f A Y) x

private lemma anchored_nonneg (hf : Repulsive f) (Y : Option (Fin n) → Space d)
    (x : Space d) : 0 ≤ anchored f A L Y x :=
  Set.indicator_nonneg (fun _ _ => positive hf Y) x

private lemma anchored_total (f : Space d → ℝ) (A : Set (Space d)) (L : ℝ)
    (Y : Option (Fin n) → Space d) :
    (∫ x, anchored f A L Y x) = volume.real (closedBall (0:Space d) L) * density f A Y := by
  unfold anchored
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
    Measure.real,Measure.addHaar_closedBall_center]
  rfl

private lemma anchored_int (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (L : ℝ) (n : ℕ) :
    Integrable (Function.uncurry (anchored (n := n) f A L)) (volume.prod volume) := by
  let S := {q : (Option (Fin n) → Space d) × Space d | dist q.2 (q.1 none) ≤ L}
  have hs : MeasurableSet S := measurableSet_le (measurable_snd.dist
    ((measurable_pi_apply none).comp measurable_fst)) measurable_const
  have hm : Measurable (Function.uncurry (anchored (n := n) f A L)) := by
    convert ((density_meas (n := n) hf ha).comp measurable_fst).indicator hs using 1
    ext q
    by_cases hx : dist q.2 (q.1 none) ≤ L <;>
      simp [Function.uncurry,anchored,Set.indicator,mem_closedBall,S,hx]
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun Y => ?_,?_⟩
  · change Integrable (anchored f A L Y)
    unfold anchored
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine ((density_int (n := n) hf ha hv).const_mul
    (volume.real (closedBall (0:Space d) L))).congr (.of_forall fun Y => ?_)
  dsimp only
  rw [← anchored_total]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (Real.norm_of_nonneg (anchored_nonneg hf Y x)).symm

private lemma anchored_bound (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (x : Space d) (L : ℝ) (n : ℕ) :
    (∫ Y : Option (Fin n) → Space d, density f (A ∩ closedBall x L) Y) ≤
      ∫ Y : Option (Fin n) → Space d, anchored f A L Y x := by
  let S := (fun Y : Option (Fin n) → Space d => Y none) ⁻¹' closedBall x L
  have hs : MeasurableSet S := measurableSet_closedBall.preimage (measurable_pi_apply none)
  have he (Y : Option (Fin n) → Space d) :
      anchored f A L Y x = S.indicator (density f A) Y := by
    by_cases hy : dist x (Y none) ≤ L <;>
      simp [anchored,Set.indicator,S,mem_closedBall,dist_comm (Y none) x,hy]
  simp_rw [he]
  refine integral_mono_of_nonneg (.of_forall fun _ => positive hf _)
    ((density_int (n := n) hf ha hv).indicator hs) (.of_forall fun Y => ?_)
  by_cases hy : Y none ∈ closedBall x L
  · rw [Set.indicator_of_mem (show Y ∈ S from hy)]
    exact order hf Set.inter_subset_left Y
  rw [Set.indicator_of_notMem (show Y ∉ S from hy)]
  have hz : inside (A ∩ closedBall x L) Y = 0 :=
    prod_eq_zero (mem_univ none)
      (Set.indicator_of_notMem (show Y none ∉ A ∩ closedBall x L from fun h => hy h.2) _)
  simp [density,Canon.cluster,hz]

private lemma one_term (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (L : ℝ) (n : ℕ) :
    ∃ u : Space d → ℝ, Integrable u ∧
      (∀ x, |clusterCoeff f (A ∩ closedBall x L) (n+1)| ≤ u x) ∧
      (∫ x, u x) = volume.real (closedBall (0:Space d) L) * |clusterCoeff f A (n+1)| := by
  have hi := anchored_int hf ha hv L n
  refine ⟨fun x => (∫ Y : Option (Fin n) → Space d, anchored f A L Y x) / (n+1).factorial,
    hi.integral_prod_right.div_const _,?_,?_⟩
  · intro x
    rw [← density_total hf]
    exact div_le_div_of_nonneg_right (anchored_bound hf ha hv x L n) (by positivity)
  rw [integral_div,← integral_integral_swap hi]
  simp_rw [anchored_total,integral_const_mul,← density_total hf,mul_div_assoc]

/-- An integrable upper bound for each Taylor section on translated patches. -/
lemma majorant (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (L : ℝ) (ht : 0 < t) (N : ℕ) :
    ∃ u : Space d → ℝ, Integrable u ∧ (∀ x, headSum f (A ∩ closedBall x L) t N ≤ u x) ∧
      (∫ x, u x) = volume.real (closedBall (0:Space d) L) * headSum f A t N := by
  induction N with
  | zero => exact ⟨fun _ => 0,integrable_zero _ _ _,by simp [headSum,clusterCoeff]⟩
  | succ n ih =>
    obtain ⟨u,hu,hu',hu''⟩ := ih
    obtain ⟨v,hv,hv',hv''⟩ := one_term hf ha hv L n
    refine ⟨fun x => u x + v x * t^(n+1),hu.add (hv.mul_const _),?_,?_⟩
    · intro x
      rw [headSum,sum_range_succ]
      exact add_le_add (hu' x) (mul_le_mul_of_nonneg_right (hv' x) (by positivity))
    rw [integral_add hu (hv.mul_const _),integral_mul_const,hu'',hv'',headSum,headSum,
      sum_range_succ _ (n+1),mul_add,mul_assoc]

lemma section_nonneg (f : Space d → ℝ) (A : Set (Space d)) (ht : 0 < t) (N : ℕ) :
    0 ≤ headSum f A t N := sum_nonneg fun _ _ => by positivity

end
end MayerRatios.Front.Cover

namespace MayerRatios.Front

open MeasureTheory Metric Cover

/-- A cluster contributes to the translated patches with at most the volume of one cube. -/
theorem patchTotal {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {A : Set (Space d)} (ha : MeasurableSet A) (hv : 0 < volume.real A)
    {L h t H : ℝ} (hL : 0 < L) (ht : 0 < t) (N : ℕ)
    (hp : ∀ x ∈ centres A L h, H ≤ headSum f (A ∩ Metric.closedBall x L) t N) :
    H * volume.real (centres A L h) ≤
      volume.real (Metric.closedBall (0 : Space d) L) * headSum f A t N := by
  have hV : volume A ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hv).2.ne
  have hC := centresMeas ha L h
  have hF := measure_ne_top_of_subset (centres_sub A L h) hV
  have hD := Spread.cube_mass (0 : Space d) hL
  obtain ⟨u,hu,hu',hu''⟩ := majorant hf ha hV L ht N
  have hi : (∫ _ in centres A L h, H) ≤ ∫ x, u x := by
    refine (setIntegral_mono_on (integrableOn_const hF) hu.integrableOn hC
      (fun x hx => (hp x hx).trans (hu' x))).trans ?_
    exact setIntegral_le_integral hu (.of_forall fun x =>
      (section_nonneg f _ ht N).trans (hu' x))
  rw [setIntegral_const,smul_eq_mul,mul_comm _ H] at hi
  rw [mul_comm (volume.real _),← div_le_iff₀ hD]
  refine (div_le_div_of_nonneg_right hi hD.le).trans_eq ?_
  rw [hu'',mul_div_cancel_left₀ _ hD.ne']

end MayerRatios.Front
