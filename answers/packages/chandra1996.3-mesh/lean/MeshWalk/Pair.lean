module

public import MeshWalk.Deterministic

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace MeshWalk


/-- Products of independent uniform sign arrays are uniform. See `lem:pair`. -/
theorem signPairs {X : Type} [Fintype X] (f : (X → Bool) → ℝ) :
    ∑ s : X → Bool, ∑ t : X → Bool, f (relative s t) =
      Fintype.card (X → Bool) * ∑ w : X → Bool, f w := by
  have h (s : X → Bool) : (∑ t : X → Bool, f (relative s t)) = ∑ w, f w := by
    have inv : Function.Involutive (relative s) := by
      intro t
      funext x
      simp only [relative]
      cases s x <;> cases t x <;> rfl
    exact Equiv.sum_comp inv.toPerm f
  simp_rw [h]
  simp

/-- Resolve the two possible vertical diagonals into mean and signed terms. See `lem:vertical`. -/
theorem verticalStep (s t : Bool) (a b c d : ℝ) :
    diagonal s t a b c d = (a+b+c+d)/4 +
      (if s ^^ t then (-1:ℝ) else 1) * ((a-b-c+d)/4) := by
  cases s <;> cases t <;> norm_num [diagonal] <;> ring

/-- The skew product is controlled by the simultaneous killed shift. See `lem:tensor`. -/
theorem tensorEstimate {I : Type} [Fintype I] (a : I → ℝ)
    (D : (I → ℝ) → I → ℝ) (u : I → I → ℝ)
    (ha : ∀ i, (a i)^2 ≤ 1)
    (hd : ∀ v, ∑ i, (D v i)^2 ≤ ∑ i, (1-(a i)^2)*(v i)^2) :
    ∑ i, ∑ j, (tensor D u i j)^2 ≤
      ∑ i, ∑ j, (1-a i*a j)^2 * (u i j)^2 := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j, ∑ i, (1-(a i)^2)*(D (u i) j)^2 :=
      sum_le_sum fun j _ => hd (fun r => D (u r) j)
    _ = ∑ i, ∑ j, (1-(a i)^2)*(D (u i) j)^2 := sum_comm
    _ ≤ ∑ i, (1-(a i)^2)*∑ j, (1-(a j)^2)*(u i j)^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hd (u i)) (sub_nonneg.mpr (ha i))
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [sq_nonneg (a i - a j)]

end MeshWalk
