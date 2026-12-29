module

public import FiberBound.AxisRail

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Layer

lemma sum_blocks (A : Finset ℕ) (T : Set ℤ) (P : ℕ) [NeZero P] :
    (∑ u : ZMod P, ((block A T u).card:ℝ)) =
      P*(1+((A.card:ℝ)-1)*covered A T P) := by
  let f (i : ℕ) : ℝ := 1+((A.card:ℝ)-1)*(if hit A T i then 1 else 0)
  have h (u : ZMod P) : ((block A T u).card:ℝ) = f u.val := by
    unfold block f
    split <;> simp
  have hp : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  simp_rw [h]
  rw [sum_mod f,Selection.covered_sum]
  unfold f
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
  field_simp

end Layer

open Layer

/-- Companion Proposition 23 `prop:packingLower`.
A periodic packing gives periodic finite cells with an explicit degree guarantee. -/
theorem packingLower (A : Finset ℕ) (h₀ : 0 ∈ A)
    (T : Set ℤ) (hp : packing A T) (P : ℕ) (hP : 0 < P) (ht : repeats T P)
    (n : ℕ) (hn : 0 < n) :
    ∃ b ∈ Virtual.periodic (adjacent A) frame,
      (2+(2*(A.card:ℝ)-2)*covered A T P)*(1-1/(n:ℝ)) ≤ b := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero P := ⟨hP.ne'⟩
  refine ⟨_,⟨State P n, inferInstance,classes A T,inferInstance,Layer.partition hp ht,?_,rfl⟩,?_⟩
  · intro g
    have hg : move frame g = shift g⁻¹ := by simpa using frame_shift g⁻¹
    refine ⟨Equiv.subRight (phase P n g⁻¹),fun s v => ?_⟩
    rw [hg]
    exact classes_shift A T s g⁻¹ v
  apply le_trans _ (div_le_div_of_nonneg_right (sum_le_sum (s := univ)
    (fun s _ => at_root h₀ T (s:State P n))) (by positivity))
  rw [Fintype.sum_prod_type]
  simp only [State,Fintype.card_prod,ZMod.card,←sum_mul,span_sum,←mul_sum,sum_blocks]
  push_cast
  exact le_of_eq (by field_simp)

end Axis

end FiberBound
