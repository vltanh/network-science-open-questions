module

public import TupleAgreement.Block
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X A B : Type} {m : ℕ} [Fintype X]

private theorem exposure (v : X → B) (p q : Panel X m) :
    ∑ π : Equiv.Perm X, (vote (v ∘ π) p)^2 =
      ∑ π : Equiv.Perm X, (vote (v ∘ π) q)^2 := by
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
  let e := Equiv.mulRight ρ
  refine (Equiv.sum_comp e (fun π => (vote (v ∘ π) p)^2)).symm.trans ?_
  apply sum_congr rfl
  intro π _
  change (vote (v ∘ (π * ρ)) p)^2 = _
  have he : (⇑(π * ρ)) ∘ anchor p = (⇑π) ∘ anchor q := by
    ext i
    simp only [Function.comp_apply,anchor,Equiv.Perm.mul_apply,hρ]
  rw [vote,vote,mapped,mapped,anchors,anchors,List.map_ofFn,List.map_ofFn,he]
  simp only [left,right,Equiv.Perm.mul_apply,hρ]

private theorem common (m : ℕ) (u : X → A) (v : X → B) :
    (#(window m u v .joint):ℚ) =
      ∑ p : Panel X m, (vote u p)^2 * (vote v p)^2 := by
  rw [show window m u v .joint = univ.filter (fun p : Panel X m => signed u v p ≠ 0) by
       ext p; simp only [joint,mem_filter,mem_univ,true_and], ← sum_boole]
  apply sum_congr rfl
  intro p _
  rcases trit u p with h|h|h <;> rcases trit v p with k|k|k <;> norm_num [signed,h,k]

/-- Mean joint exposure under the permutation null, `lem:mean`. -/
theorem meanSupport {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) :
    (Fintype.card (Panel X m):ℚ) *
        (∑ π : Equiv.Perm X, (#(window m u (v ∘ π) .joint):ℚ)) =
      (Fintype.card (Equiv.Perm X):ℚ) * #(active m u) * #(active m v) := by
  let g := fun p : Panel X m => ∑ π : Equiv.Perm X, (vote (v ∘ π) p)^2
  have hs : ∑ p, g p =
      (Fintype.card (Equiv.Perm X):ℚ) * #(active m v) := by
    unfold g
    rw [sum_comm]
    simp only [norm, invariant, sum_const, card_univ, nsmul_eq_mul]
  simp only [common]
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ p : Panel X m, (vote u p)^2 *
        ((Fintype.card (Equiv.Perm X):ℚ) * #(active m v)) := by
      apply sum_congr rfl
      intro p _
      rw [← hs, ← mul_sum]
      change (Fintype.card (Panel X m):ℚ) * ((vote u p)^2 * g p) = _
      rw [show ∑ q, g q = (Fintype.card (Panel X m):ℚ) * g p by
        rw [sum_congr rfl (show ∀ q ∈ univ, g q = g p from fun q _ => exposure v q p),
          sum_const,card_univ,nsmul_eq_mul]]
      ring
    _ = _ := by rw [← sum_mul, norm]; ring

end TupleAgreement
