module

public import Entrance.InverseGrid
public import Entrance.Scaling

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

open ProfileLaw

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m r k : ℕ} {s u h t : ℝ} {B : Ω → ℝ → ℝ} {A : GraphArray}
  {F : (Fin m → ℝ) → ℝ}

abbrev Pure (μ : Measure Ω) (B : Ω → ℝ → ℝ) :=
  DriverLaw μ B (fun _ _ => 0) (fun _ => 0)

theorem measured_output {X : Ω → ℝ → ℝ} (hm : Measurable X)
    (hx : ∀ᵐ ω ∂μ, X ω 0 = 0) (r : ℕ) (h : ℝ) (k : ℕ) (s : Fin m → ℝ)
    (hf : Continuous F) :
    (∫ v, F (outputs r h k s v)
      ∂(law μ X hm (r*(k+1)^2) (mesh h (k+1)) : Measure (Coordinates _))) =
      ∫ ω, F (monitors r h k s (X ω)) ∂μ := by
  let n := r * (k+1)^2
  let δ := mesh h (k+1)
  change (∫ v, (F ∘ outputs r h k s) v ∂μ.map (vector n δ ∘ X)) = _
  rw [integral_map ((measurable_vector _ _).comp hm).aemeasurable
    (hf.comp (outputs_cont r h k s)).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hx] with ω hω
  exact congrArg F (outputs_eq r h k s (X ω) hω)

omit [MeasurableSpace Ω] in
theorem pure_control (ω : Ω) :
    Driver.controlled (fun _ => 0) (fun _ _ => 0) ω := by
  refine Eventually.of_forall fun k w _ => ?_
  simpa only [jumpPrefix,zero_mul,sum_const_zero,sub_zero,abs_zero] using (Driver.scale_pos k).le

theorem monitor_fdd (hB : Pure μ B) (ha : Scaling A t) (r : ℕ) (hh : 0 < h)
    (k : ℕ) (s : Fin m → ℝ) (hf : Continuous F)
    (hb : ∃ C, ∀ v w, dist (F (outputs r h k s v)) (F (outputs r h k s w)) ≤ C) :
    Tendsto (fun n => ∫ z, F (monitors r h k s (rowPath A B n z))
      ∂product μ (weight A n)) atTop
      (𝓝 (∫ ω, F (monitors r h k s (basePath B t ω)) ∂μ)) := by
  obtain ⟨C,hC⟩ := hb
  let m' := r*(k+1)^2
  let δ := mesh h (k+1)
  let g : BoundedContinuousFunction (Coordinates m') ℝ :=
    ⟨⟨F ∘ outputs r h k s,hf.comp (outputs_cont r h k s)⟩,C,hC⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (law_tendsto (scaledProfile A t ha).2 hB pure_control m'
      (mesh_pos hh (Nat.succ_pos k)).le) g
  let X := height B (jumpSum (fun _ => 0) (fun _ _ => 0)) t (1-jumpCubic (fun _ => 0))
  have he : X = basePath B t := by
    funext ω w
    simp [X,height, jumpCubic, basePath, jumpSum, jumpPrefix]
  have h₁ (n : ℕ) : (∫ v, g v ∂(law (product μ (weight A n)) (rowPath A B n)
      (row_measurable A n hB) m' δ : Measure (Coordinates m'))) =
      ∫ z, F (monitors r h k s (rowPath A B n z)) ∂product μ (weight A n) :=
    measured_output (row_measurable A n hB) (row_starts A n hB) r h k s hf
  have h₂ : (∫ v, g v ∂(law μ X (sum_path_measurable hB _ _) m' δ :
      Measure (Coordinates m'))) = ∫ ω, F (monitors r h k s (basePath B t ω)) ∂μ := by
    rw [← he]
    exact measured_output (sum_path_measurable hB _ _) (height_starts hB (fun _ => le_rfl)
      t (1-jumpCubic (fun _ => 0))) r h k s hf
  change Tendsto (fun n => ∫ v, g v ∂(law (product μ (weight A n)) (rowPath A B n)
    (row_measurable A n hB) m' δ : Measure (Coordinates m'))) atTop
    (𝓝 (∫ v, g v ∂(law μ X (sum_path_measurable hB _ _) m' δ : Measure (Coordinates m')))) at ht
  simpa only [h₁,h₂] using ht

theorem monitor_tests (hB : Pure μ B) (ha : Scaling A t) (r : ℕ) (hh : 0 < h)
    (k : ℕ) (s : Fin m → ℝ) :
    tests (fun n => product μ (weight A n))
      (fun n z => monitors r h k s (rowPath A B n z)) μ
      (fun ω => monitors r h k s (basePath B t ω)) := by
  intro f C L hf hC
  exact monitor_fdd hB ha r hh k s hf.continuous ⟨C,fun _ _ => hC _ _⟩

theorem monitor_coordinate (hB : Pure μ B) (ha : Scaling A t) (r : ℕ) (hh : 0 < h)
    (k : ℕ) (s : Fin m → ℝ) (i : Fin m) :
    Tendsto (fun n => ∫ z, monitors r h k s (rowPath A B n z) i ∂product μ (weight A n)) atTop
      (𝓝 (∫ ω, monitors r h k s (basePath B t ω) i ∂μ)) := by
  refine monitor_fdd (F := fun x => x i) hB ha r hh k s (continuous_apply _)
    ⟨r*h+r*h,fun x y => ?_⟩
  rw [Real.dist_eq]
  exact (abs_sub _ _).trans
    (add_le_add (output_bound hh.le r k (s i) x) (output_bound hh.le r k (s i) y))

end Inverse

end Forward
end Entrance
