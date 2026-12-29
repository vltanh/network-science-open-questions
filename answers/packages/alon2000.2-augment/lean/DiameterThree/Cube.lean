module

public import DiameterThree.Lift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

/-- A Cartesian product of cliques with a single dominating coordinate plane. See `thm:cube`. -/
theorem cube (q k : ℕ) (hq : 0 < q) : Witness (q^3+k+1) (3*q) (q^2+k) := by
  let W := Fin q × Fin q × Fin q
  let R := fun x y : W =>
    (x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2.2 = y.2.2) ∨ (x.1 = y.1 ∧ x.2.1 = y.2.1)
  let G := SimpleGraph.fromRel R
  have step (x y : W) (h : R x y) : Step G x y := by
    by_cases e : x = y
    · exact Or.inl e
    · exact Or.inr ((SimpleGraph.fromRel_adj R _ _).mpr ⟨e,Or.inl h⟩)
  have hd : Bounded G (3*q) := by
    rintro ⟨a,b,c⟩
    let A := univ.image (fun i : Fin q => (i,b,c))
    let B := univ.image (fun i : Fin q => (a,i,c))
    let C := univ.image (fun i : Fin q => (a,b,i))
    have sub : G.neighborFinset (a,b,c) ⊆ A ∪ B ∪ C := by
      rintro ⟨u,v,w⟩ h
      have e := ((SimpleGraph.fromRel_adj R _ _).mp ((G.mem_neighborFinset _ _).mp h)).2
      simp only [R, Prod.mk.injEq] at e
      simp only [A, B, C, mem_union, mem_image, mem_univ, true_and]
      rcases e with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
          (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)) <;> simp
    have e : #A ≤ q := card_image_le.trans (by simp)
    have f : #B ≤ q := card_image_le.trans (by simp)
    have g : #C ≤ q := card_image_le.trans (by simp)
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h
    have := card_union_le A B
    have m : G.degree (a,b,c) ≤ 3*q := by omega
    convert m using 1
    congr 1
    exact Subsingleton.elim _ _
  have hr : Three G := by
    rintro ⟨a,b,c⟩ ⟨u,v,w⟩
    exact ⟨(u,b,c), (u,v,c), step _ _ (Or.inl rfl),
      step _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩)), step _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  let z : Fin q := ⟨0,hq⟩
  let i := fun p : Fin q × Fin q => (z,p)
  let A := univ.image i
  have dom : Dominates G A := by
    intro x
    exact ⟨i x.2, mem_image_of_mem _ (mem_univ _), step _ _ (Or.inl rfl)⟩
  have a : A.card = q^2 := by
    have hi : Function.Injective i := fun _ _ h => congrArg Prod.snd h
    simp [A, card_image_of_injective _ hi, sq]
  have e : Fintype.card W = q^3 := by simp [W, pow_succ, mul_assoc]
  have w := lift W G _ hd hr A dom k
  rwa [a,e] at w

end DiameterThree
