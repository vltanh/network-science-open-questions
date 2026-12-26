module

public import FixedEdges.Defs

/-! Counting bijections that preserve a label. -/

public noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {I X Y : Type}

abbrev Preserves (f : X → I) (g : Y → I) :=
  {θ : X ≃ Y // ∀ x, g (θ x) = f x}

private def restriction {f : X → I} {g : Y → I} (θ : Preserves f g) (i : I) :
    {x // f x = i} ≃ {y // g y = i} :=
  θ.val.subtypeEquiv (fun x => by rw [θ.property])

private def restrictEquiv (f : X → I) (g : Y → I) :
    Preserves f g ≃ ((i : I) → {x // f x = i} ≃ {y // g y = i}) where
  toFun θ := restriction θ
  invFun es := ⟨Equiv.ofFiberEquiv es, Equiv.ofFiberEquiv_map es⟩
  left_inv θ := by
    apply Subtype.ext
    ext x
    rfl
  right_inv es := by
    funext i
    ext ⟨x, hx⟩
    subst i
    rfl

lemma equiv_count [Finite X] [Finite Y] (h : Nat.card X = Nat.card Y) :
    Nat.card (X ≃ Y) = (Nat.card X).factorial := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have e := Classical.choice (Finite.card_eq.mp h)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_equiv e]

lemma preserving_count [Fintype I] [Finite X] [Finite Y] (f : X → I) (g : Y → I)
    (h : ∀ i, Nat.card {x // f x = i} = Nat.card {y // g y = i}) :
    Nat.card (Preserves f g) = ∏ i, Nat.factorial (Nat.card {x // f x = i}) := by
  rw [Nat.card_congr (restrictEquiv f g), Nat.card_pi]
  exact prod_congr rfl (fun i _ => equiv_count (h i))

lemma repeat_count [Fintype I] (k e : I → ℕ) :
    Nat.card (Preserves (fun i => (k i, e i)) (fun i => (k i, e i))) = repeats k e := by
  let s := univ.image (fun i => (k i, e i))
  let a : I → s := fun i => ⟨(k i, e i), mem_image_of_mem _ (mem_univ i)⟩
  have hc (p : s) : Nat.card {i // a i = p} = multiplicity k e p := by
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl I)
    intro i
    exact Subtype.ext_iff
  have ht : Preserves (fun i => (k i, e i)) (fun i => (k i, e i)) ≃ Preserves a a :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => forall_congr' fun _ => by rw [Subtype.ext_iff]; rfl)
  rw [Nat.card_congr ht, preserving_count a a (fun _ => rfl)]
  simp_rw [hc]
  exact Finset.prod_attach s (fun x => (multiplicity k e x).factorial)

end FixedEdges
