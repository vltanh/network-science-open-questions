module

public import DiameterThree.Saturate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

/-- A connected product construction at actual degree 3(q−1). See `thm:product`. -/
theorem connectedCube (q k : ℕ) (hq : 2 ≤ q) :
    ExactWitness (q^3 + k) (3*(q-1)) ((q-1)^2 + k) := by
  let W := Fin q × Fin q × Fin q
  let z : Fin q := ⟨0,by omega⟩
  let R := fun x y : W =>
    (x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2.2 = y.2.2) ∨ (x.1 = y.1 ∧ x.2.1 = y.2.1)
  let G := SimpleGraph.fromRel R
  have step (x y : W) (h : R x y) : Step G x y := by
    by_cases e : x = y
    · exact Or.inl e
    exact Or.inr ((SimpleGraph.fromRel_adj R _ _).mpr ⟨e, Or.inl h⟩)
  let E := fun i : Fin q => univ.erase i
  have cardE (i : Fin q) : #(E i) = q-1 := by simp [E]
  have hd : Bounded G (3*(q-1)) := by
    rintro ⟨a,b,c⟩
    let A := (E a).image (fun i => (i,b,c))
    let B := (E b).image (fun i => (a,i,c))
    let C := (E c).image (fun i => (a,b,i))
    have sub : G.neighborFinset (a,b,c) ⊆ A ∪ B ∪ C := by
      rintro ⟨u,v,w⟩ h
      obtain ⟨f,e⟩ := (SimpleGraph.fromRel_adj R _ _).mp ((G.mem_neighborFinset _ _).mp h)
      simp only [R, Prod.mk.injEq] at e
      simp only [A,B,C,E,mem_union,mem_image,mem_erase,mem_univ,and_true]
      rcases e with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
          (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)) <;> simp [W] at f ⊢ <;> exact Ne.symm f
    have e : #A ≤ q-1 := card_image_le.trans (cardE _).le
    have f : #B ≤ q-1 := card_image_le.trans (cardE _).le
    have g : #C ≤ q-1 := card_image_le.trans (cardE _).le
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h
    have := card_union_le A B
    convert (show G.degree (a,b,c) ≤ 3*(q-1) by omega) using 1
    congr 1
    exact Subsingleton.elim _ _
  have hr : Three G := by
    rintro ⟨a,b,c⟩ ⟨u,v,w⟩
    exact ⟨(u,b,c), (u,v,c), step _ _ (Or.inl rfl),
      step _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩)), step _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  let B := ((E z) ×ˢ (E z)).image fun p => (z,p)
  have hb : Spokes G (z,z,z) B := by
    rintro ⟨i,j,l⟩
    refine ⟨(z,j,l),step _ _ (.inl rfl),?_⟩
    by_cases a : j = z
    · subst j; exact .inl (step _ _ (.inr (.inr ⟨rfl,rfl⟩)))
    by_cases b : l = z
    · subst l; exact .inl (step _ _ (.inr (.inl ⟨rfl,rfl⟩)))
    right; exact mem_image.mpr ⟨(j,l),by simp [E,a,b],rfl⟩
  have hB : #B ≤ (q-1)^2 := card_image_le.trans (by simp [cardE,sq])
  have hc : Fintype.card W = q^3 := by simp [W, pow_succ, mul_assoc]
  have n : 3*q ≤ q^3 := by nlinarith [Nat.mul_le_mul_left q (show 3 ≤ q^2 by nlinarith)]
  have w := spokesTransfer W G _ (by omega) hd hr (by omega) _ _ hb k
  rw [hc] at w
  apply saturate _ (by omega)
  obtain ⟨V,inst,X,Y,a,b,c,d,f,g⟩ := w
  exact ⟨V,inst,X,Y,a,b,c,d,by omega,g⟩

end DiameterThree
