module

public import MayerRatios.BranchShift

@[expose] public section

namespace MayerRatios.Fork

open Finset MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ}

lemma single_total (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ p : Single ι, stemCost f p = massAt (forward (c f)) (Fintype.card ι) := by
  have h := allocate (ι := ι) (fun U => Pointed (Branch U)) (fun U => Stem (Trunk U))
    (fun _ => pointCost f) (fun _ _ => 1) _ _ (fun _ => marked_count hf _) (fun _ => stem_count _)
  rw [one_step] at h
  simpa only [mul_one,stemCost] using h

lemma right_total (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ p : Right ι, rightCost f p =
      massAt (multiple (starMass f) (forward (forward (c f)))) (Fintype.card ι) := by
  rw [← two_steps]
  exact allocate (ι := ι) (fun U => Pointed (Branch U)) (fun U => Twins (Trunk U))
    (fun _ => pointCost f) (fun _ _ => starMass f) _ _
    (fun _ => marked_count hf _) (fun _ => twins_count _ _)

lemma double_total (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ p : Double ι, doubleCost f p =
      massAt (multiple (starMass f) (forward (forward (convolution (c f) (c f)))))
        (Fintype.card ι) := by
  rw [← conv_shift,← conv_shift,← conv_scaled]
  exact allocate (ι := ι) (fun U => Pointed (Branch U)) (fun U => Right (Trunk U))
    (fun _ => pointCost f) (fun _ => rightCost f) _ _
    (fun _ => marked_count hf _) (fun _ => right_total hf _)

lemma arms_total (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ p : Arms ι, armCost f p = massAt (armSeries (c f) (starMass f)) (Fintype.card ι) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [armCost,single_total hf,double_total hf,massAt,armSeries,Pi.add_apply,mul_add,add_assoc]

/-- The marked trunk contributes the last factor of the convolution. -/
lemma plan_total (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ p : Plan ι, planCost f p =
      massAt (convolution (armSeries (c f) (starMass f)) (c f)) (Fintype.card ι) :=
  allocate (ι := ι) (fun U => Arms (Branch U)) (fun U => Pointed (Trunk U))
    (fun _ => armCost f) (fun _ => pointCost f) _ _
    (fun _ => arms_total hf _) (fun _ => marked_count hf _)

end
end MayerRatios.Fork
