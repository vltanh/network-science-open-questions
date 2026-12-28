module

public import TupleAgreement.Vote

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X A B : Type} {m : ℕ}

theorem mapped (u : X → A) (π : Equiv.Perm X) (s t : X) (l : List X) :
    scan (u ∘ π) s t l = scan u (π s) (π t) (l.map π) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [scan,List.map,Function.comp_apply,ih]

private theorem negated (u : X → A) (p : Panel X m) (π : Equiv.Perm X) :
    vote (u ∘ (π * Equiv.swap (left p) (right p))) p = -vote (u ∘ π) p := by
  let e := Equiv.swap (left p) (right p)
  have he : (anchors p).map (π * e) = (anchors p).map π := by
    apply List.map_congr_left
    intro r h
    exact congrArg π (Equiv.swap_apply_of_ne_of_ne (separate p h).1 (separate p h).2)
  unfold vote
  rw [mapped,mapped,he,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact reverse _ _ _ _

variable [Fintype X]

/-- The permutation sum of the raw index vanishes, `thm:centered`. -/
theorem centered {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) :
    ∑ π : Equiv.Perm X, raw m u (v ∘ π) = 0 := by
  unfold raw
  rw [sum_comm]
  apply sum_eq_zero
  intro p _
  let e := Equiv.mulRight (Equiv.swap (left p) (right p))
  have h :
      (∑ π : Equiv.Perm X, signed u (v ∘ π) p) =
        ∑ π : Equiv.Perm X, -signed u (v ∘ π) p := by
    refine (Equiv.sum_comp e (fun π => signed u (v ∘ π) p)).symm.trans ?_
    apply sum_congr rfl
    intro π _
    change signed u (v ∘ (π * Equiv.swap (left p) (right p))) p = _
    rw [signed,signed,negated,mul_neg]
  rw [sum_neg_distrib] at h
  linarith

theorem invariant (m : ℕ) (u : X → A) (π : Equiv.Perm X) :
    #(active m (u ∘ π)) = #(active m u) := by
  let e : Panel X m ≃ Panel X m := Equiv.embeddingCongr (Equiv.refl _) π
  apply card_equiv e
  intro p
  simp only [active, mem_filter, mem_univ, true_and]
  rw [vote, vote, mapped, anchors, List.map_ofFn]
  rfl

private theorem fixed (m : ℕ) (u : X → A) (v : X → B) (π : Equiv.Perm X)
    {w : Mode} (hw : w ≠ .joint) : #(window m u (v ∘ π) w) = #(window m u v w) := by
  cases w with
  | all | first => rfl
  | second => exact invariant _ _ _
  | joint => contradiction
  | larger => rw [maxCard,maxCard,invariant]

/-- Chance centering for the fixed normalizers, `thm:chance`. -/
theorem chance {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B)
    {w : Mode} (hw : w ≠ .joint) :
    ∑ π : Equiv.Perm X, index m u (v ∘ π) w = 0 := by
  simp only [index,fixed m u v _ hw,div_eq_mul_inv]
  rw [← sum_mul, centered,zero_mul]

end TupleAgreement
