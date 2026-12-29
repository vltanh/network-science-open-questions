module

public import ActorMerge.Pair

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ActorMerge

variable {V : Type}

/-- Normalizing sign weights preserves independence. See `lem:signs`. -/
theorem signLaw {I : Type} [Fintype I] (u v : I → ℝ)
    (h : ∀ i, 0 < u i + v i) (b : I → Bool) :
    signMass u v b / (∑ x, signMass u v x) =
    signMass (fun i => u i / (u i + v i)) (fun i => v i / (u i + v i)) b := by
  have total : (∑ x, signMass u v x) = ∏ i, (u i + v i) := by
    simpa [signMass] using (Fintype.prod_sum
      (fun i (x : Bool) => if x then u i else v i)).symm
  have hpos := prod_pos (s:=univ) (fun i _ => h i)
  rw [total]
  unfold signMass
  rw [← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  split <;> rfl

/-- Common odds determine the conditional mass of each pattern. See `thm:odds`. -/
theorem commonOdds {I : Type} [Fintype I] (u v : I → ℝ) {z : ℝ}
    (hz : 0 < z) (hv : ∀ i, 0 < v i) (h : ∀ i, u i = z * v i) (b : I → Bool) :
    signMass u v b / (∑ x, signMass u v x) = z ^ heads b / (1+z) ^ Fintype.card I := by
  rw [signLaw u v (by intro i;rw [h i];have := hv i; positivity)]
  calc
    _ = ∏ i, (if b i then z else 1) / (1+z) := by
      refine prod_congr rfl fun i _ => ?_
      have := hv i
      simp only [h i]
      split <;> field_simp <;> ring
    _ = _ := by rw [prod_div_distrib,←prod_filter,prod_const,prod_const,card_univ];rfl

end ActorMerge
