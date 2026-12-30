module

public import MayerRatios.Shifted

@[expose] public section

namespace MayerRatios.Away

open Filter Topology MeasureTheory Finset
open Test Graft
open scoped Classical
noncomputable section

namespace Weighted

variable {d : ℕ} {f : Space d → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

def pinnedKernel (f : Space d → ℝ) (b : Space d) (x : ι → Space d) :=
  kernel f (fun _ => 1) x * background f b x

def pinnedBlock (f : Space d → ℝ) (b : Space d) (x : Option ι → Space d) :=
  block f (fun _ => 1) x * background f b x

lemma background_meas (hf : Repulsive f) (b : Space d) :
    Measurable (background (ι := ι) f b) :=
  Finset.measurable_prod _ fun i _ => measurable_const.sub
    (hf.meas.comp ((measurable_pi_apply i).add measurable_const))

lemma background_range (hf : Repulsive f) (b : Space d) (x : ι → Space d) :
    0 ≤ background f b x ∧ background f b x ≤ 1 := by
  have hp (i : ι) : 0 ≤ 1 - f (x i + b) := sub_nonneg.mpr (hf.le_one _)
  exact ⟨prod_nonneg fun i _ => hp i,
    prod_le_one₀ (fun i _ => hp i) (fun i _ => sub_le_self _ (hf.nonneg _))⟩

lemma kernel_range (hf : Repulsive f) (b : Space d) (x : ι → Space d) :
    0 ≤ pinnedKernel f b x ∧ pinnedKernel f b x ≤ kernel f (fun _ => 1) x :=
  ⟨mul_nonneg (positive hf unit_gate _) (background_range hf b x).1,
    mul_le_of_le_one_right (positive hf unit_gate _) (background_range hf b x).2⟩

lemma pinned_kernel_int (ι : Type) [Fintype ι] (hf : Repulsive f) (b : Space d) :
    Integrable (pinnedKernel (ι := ι) f b) volume :=
  (kernel_integral ι hf unit_gate).1.mono_nonneg
    ((kernel_meas hf unit_gate).mul (background_meas hf b)).aestronglyMeasurable
    (Eventually.of_forall fun x => (kernel_range hf b x).1)
    (Eventually.of_forall fun x => (kernel_range hf b x).2)

lemma pinned_block_int (ι : Type) [Fintype ι] (hf : Repulsive f) (b : Space d) :
    Integrable (pinnedBlock (ι := ι) f b) volume := by
  have hp (y : Option ι → Space d) : 0 ≤ block f (fun _ => 1) y := by
    rw [block_as]
    exact mul_nonneg (positive hf unit_gate _) (hit_range hf unit_gate y).1
  exact (block_int ι hf unit_gate).mono_nonneg
    ((block_meas hf unit_gate).mul (background_meas hf b)).aestronglyMeasurable
    (Eventually.of_forall fun x => mul_nonneg (hp x) (background_range hf b x).1)
    (Eventually.of_forall fun x => mul_le_of_le_one_right (hp x) (background_range hf b x).2)

lemma background_equiv (e : ι ≃ κ) (x : ι → Space d) (y : κ → Space d)
    (he : ∀ i, y (e i) = x i) (f : Space d → ℝ) (b : Space d) :
    background f b y = background f b x := by
  symm
  exact Fintype.prod_equiv e _ _ fun i => by rw [he]

lemma norm_avoid (ι : Type) [Fintype ι] (hf : Repulsive f) (b : Space d) :
    let n := Fintype.card ι
    (∫ x : ι → Space d, pinnedKernel f b x) = mass f ^ n * (n.factorial * avoid f b n) := by
  intro n
  let e := Fintype.equivFin ι
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space d) e
  have h : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ e
  have hm : 0 < mass f := hf.pos
  rw [avoid,←mul_assoc,mul_div_cancel₀ _ (by positivity),← h.integral_comp E.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he (i : ι) : E x (e i) = x i :=
    Equiv.piCongrLeft_apply_apply (fun _ => Space d) e x i
  simp only [pinnedKernel,kernel_equiv e x (E x) he hf,background_equiv e x (E x) he]

lemma norm_escape (ι : Type) [Fintype ι] (hf : Repulsive f) (b : Space d) :
    let n := Fintype.card ι
    (∫ y : Option ι → Space d, pinnedBlock f b y) =
      mass f ^ (n+1) * (n.factorial * escape f b n) := by
  intro n
  let e := Fintype.equivFin ι
  let E := MeasurableEquiv.piCongrLeft (fun _ : Option (Fin n) => Space d) (Equiv.optionCongr e)
  have h : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft _ (Equiv.optionCongr e)
  have hm : 0 < mass f := hf.pos
  rw [escape,←mul_assoc,mul_div_cancel₀ _ (by positivity),← h.integral_comp E.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have he (i : Option ι) : E y (Equiv.optionCongr e i) = y i :=
    Equiv.piCongrLeft_apply_apply (fun _ => Space d) (Equiv.optionCongr e) y i
  simp only [pinnedBlock,block_equiv e y (E y) he hf,
    background_equiv (Equiv.optionCongr e) y (E y) he]

end Weighted

end
end MayerRatios.Away
