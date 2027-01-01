module

public import ReceiverTest.ScoreMixture

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k : ℕ}

def changeWave (t : ℝ) (r : Vec k × ℝ) (v : Vec k) :=
  wave t (‖r.1‖^2 - r.2 + 2*⟪v,r.1⟫)

def conditionalWave (μ : Measure Ω) (Y : Ω → Vec k) (t : ℝ) (r : Vec k × ℝ) :=
  ∫ z, changeWave t r (Y z) ∂μ

lemma conditionalWave_integrable {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {Y : Ω → Vec k} (hm : Measurable Y)
    {R : α → Vec k × ℝ} (hr : Measurable R) (t : ℝ) :
    Integrable (fun z => conditionalWave μ Y t (R z)) ν := by
  let f := fun z : α × Ω => changeWave t (R z.1) (Y z.2)
  have hf : Integrable f (ν.prod μ) :=
    wave_integrable _ (by fun_prop)
  exact hf.integral_prod_left

lemma conditionalWave_eq (μ : Measure Ω) (Y : Ω → Vec k) (t : ℝ) (r : Vec k × ℝ) :
    conditionalWave μ Y t r =
      wave t (‖r.1‖^2-r.2) * ∫ z, wave (2*t) ⟪Y z,r.1⟫ ∂μ := by
  have he (v : Vec k) : changeWave t r v = wave t (‖r.1‖^2-r.2) * wave (2*t) ⟪v,r.1⟫ := by
    rw [changeWave, wave_add]
    congr 1
    unfold wave
    rw [← mul_assoc, mul_comm t]
  simp only [conditionalWave, he, integral_const_mul]

lemma conditionalWave_bound {X Y : Ω → Vec k} {p : State → ℝ} {V : State → Vec k}
    (hx : Block μ X p V) (hy : Block μ Y p V) (t : ℝ) (r : Vec k × ℝ) :
    ‖conditionalWave μ X t r - conditionalWave μ Y t r‖ ≤
      8*|2*t|^3 * errorDensity p V r.1 := by
  rw [conditionalWave_eq, conditionalWave_eq, ← mul_sub, norm_mul, norm_wave, one_mul]
  exact wave_match (hx.directional _) (hy.directional _) _

variable {ι : Type} [Fintype ι] {p : ι → State → ℝ} {V : ι → State → Vec k} {d L : ℝ}
    {X Y : ι → Ω → Vec k} {ν : ι → Measure Ω} [∀ i, IsProbabilityMeasure (ν i)]

lemma offWave_condition (hm : ∀ i, Measurable (Y i)) (t : ℝ) (i : ι) :
    offWave ν Y t =
      ∫ z, conditionalWave (ν i) (Y i) t (background Y (univ.erase i) z) ∂Measure.pi ν := by
  let R := background Y (univ.erase i)
  let Z := fun z : ι → Ω => Y i (z i)
  let F := fun a : (Vec k × ℝ) × Vec k => changeWave t a.1 a.2
  have hr : Measurable R := measurable_background hm _
  have hz : Measurable Z := (hm i).comp (measurable_pi_apply i)
  have hi : IndepFun R Z (Measure.pi ν) := background_indep hm i
  have hF : Measurable F := by unfold F changeWave wave; fun_prop
  have hI : Integrable F (((Measure.pi ν).map R).prod ((Measure.pi ν).map Z)) :=
    Integrable.of_bound hF.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => (norm_wave _ _).le)
  have hZ : (Measure.pi ν).map Z = (ν i).map (Y i) := by
    rw [← (measurePreserving_eval ν i).map_eq, Measure.map_map (hm i) (measurable_pi_apply i)]
    rfl
  calc
    _ = ∫ z, F (R z,Z z) ∂Measure.pi ν := by
      unfold offWave
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change wave t (offDiagonal Y z) = _
      rw [background_eq i]
      rfl
    _ = ∫ u, F u ∂((Measure.pi ν).map R).prod ((Measure.pi ν).map Z) := by
      rw [← hi.map_prod_eq_prod_map_map hr.aemeasurable hz.aemeasurable,
        integral_map (hr.prodMk hz).aemeasurable hF.aestronglyMeasurable]
    _ = _ := by
      rw [integral_prod F hI, integral_map hr.aemeasurable
        hI.integral_prod_left.aestronglyMeasurable, hZ]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      have hme : Measurable (fun y => F (R z,y)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      rw [integral_map (hm i).aemeasurable hme.aestronglyMeasurable]
      rfl

lemma exchange_one (h : Frame p V d L) (hx : ∀ j, Block (ν j) (X j) (p j) (V j))
    (hy : ∀ j, Block (ν j) (Y j) (p j) (V j))
    (i : ι) (he : ∀ j, j ≠ i → X j = Y j) (t : ℝ) :
    ‖offWave ν X t - offWave ν Y t‖ ≤
      8*|2*t|^3 * errorConstant L * energyAt (p i) (V i) := by
  let S := univ.erase i
  have he' : background X S = background Y S := by
    ext1 z
    refine sum_congr rfl fun j hj => ?_
    rw [he j (mem_erase.mp hj).1]
  have hr := measurable_background (fun j => (hy j).measurable) S
  have hX := conditionalWave_integrable (μ := ν i) (ν := Measure.pi ν) (hx i).measurable hr t
  have hY := conditionalWave_integrable (μ := ν i) (ν := Measure.pi ν) (hy i).measurable hr t
  rw [offWave_condition (fun j => (hx j).measurable) t i,
    offWave_condition (fun j => (hy j).measurable) t i, he', ← integral_sub hX hY]
  obtain ⟨hi,hb⟩ := background_error h hy S i
  apply (norm_integral_le_of_norm_le (hi.const_mul (8*|2*t|^3))
    (Eventually.of_forall fun _ => conditionalWave_bound (hx i) (hy i) _ _)).trans
  rw [integral_const_mul, mul_assoc (8*|2*t|^3)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

private lemma triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

lemma exchange_all (h : Frame p V d L) (hx : ∀ j, Block (ν j) (X j) (p j) (V j))
    (hy : ∀ j, Block (ν j) (Y j) (p j) (V j)) (t : ℝ) :
    ‖offWave ν X t - offWave ν Y t‖ ≤ 8*|2*t|^3 * errorConstant L * k := by
  let Z (S : Finset ι) (j : ι) := if j ∈ S then Y j else X j
  have hz (S : Finset ι) (j) : Block (ν j) (Z S j) (p j) (V j) := by
    unfold Z
    split <;> [exact hy j; exact hx j]
  have hs (S : Finset ι) : ‖offWave ν X t - offWave ν (Z S) t‖ ≤
      8*|2*t|^3 * errorConstant L * ∑ i ∈ S, energyAt (p i) (V i) := by
    induction S using Finset.induction_on with
    | empty =>
      have he : Z ∅ = X := by ext1 j; simp [Z]
      simp [he]
    | @insert i S hi ih =>
      have he (j) (hj : j ≠ i) : Z S j = Z (insert i S) j := by simp [Z,hj]
      apply (triangle _ (offWave ν (Z S) t) _).trans
      rw [sum_insert hi, mul_add, add_comm (_ * energyAt _ _)]
      exact add_le_add ih (exchange_one h (hz S) (hz _) i he t)
  have hu : Z univ = Y := by ext1 i; simp [Z]
  simpa only [hu, energy_sum h] using hs univ

lemma quadratic_wave_bound (h : Frame p V d L) (hx : ∀ j, Block (ν j) (X j) (p j) (V j))
    (hy : ∀ j, Block (ν j) (Y j) (p j) (V j)) (t : ℝ) :
    ‖quadraticWave ν X t - quadraticWave ν Y t‖ ≤
      2 * |t| * Real.sqrt (3*L*k/d) + 8*|2*t|^3 * errorConstant L * k := by
  have hd := remove_diagonal h hx t
  have hd' := remove_diagonal h hy t
  have he := exchange_all h hx hy t
  have h₁ := triangle (quadraticWave ν X t) (wave t k * offWave ν X t) (quadraticWave ν Y t)
  have h₂ := triangle (wave t k * offWave ν X t) (wave t k * offWave ν Y t) (quadraticWave ν Y t)
  rw [← mul_sub, norm_mul, norm_wave, one_mul, norm_sub_rev (wave t k * offWave ν Y t)] at h₂
  linarith only [hd,hd',he,h₁,h₂]

end Score
end ReceiverTest
