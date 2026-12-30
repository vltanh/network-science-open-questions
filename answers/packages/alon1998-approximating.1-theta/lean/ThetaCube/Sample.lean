module

public import ThetaCube.Words

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaCube



/-- An alphabet with few avoiding words admits a list meeting every indexed constraint. See `thm:sample`. -/
theorem sample {V : Type} [Fintype V] (R : V → V → Prop) (k n : ℕ)
    (h : n^k * ((words R univ k).card * Fintype.card V ^ (n-k)) < Fintype.card V ^ n) :
    ∃ f : Fin n → V, ∀ g : Fin k → Fin n, Function.Injective g →
      ∃ i j, R (f (g i)) (f (g j)) := by
  classical
  let I := (univ : Finset (Fin k → Fin n)).filter Function.Injective
  let C (g : Fin k → Fin n) := (univ.image g)ᶜ
  let E (g : Fin k → Fin n) := univ.filter (fun f : Fin n → V => Avoid R (f ∘ g))
  have hE (g) (hg : g ∈ I) : (E g).card ≤
      (words R univ k).card * Fintype.card V ^ (n-k) := by
    have h1 : (C g).card = n-k := by
      simp only [C,card_compl,Fintype.card_fin,
        card_image_of_injective _ ((mem_filter.mp hg).2),card_univ]
    have h2 : (E g).card ≤ (words R univ k ×ˢ (univ : Finset (↥(C g) → V))).card := by
      apply card_le_card_of_injOn (fun f => (f ∘ g, fun i : ↥(C g) => f i))
      · intro f hf
        exact mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,fun _ => mem_univ _,(mem_filter.mp hf).2⟩,mem_univ _⟩
      · intro f hf g' hg' he
        funext i
        by_cases hi : i ∈ univ.image g
        · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
          exact congrFun (congrArg Prod.fst he) j
        · exact congrFun (congrArg Prod.snd he) ⟨i,mem_compl.mpr hi⟩
    simpa only [card_product,card_univ,Fintype.card_fun,Fintype.card_coe,h1] using h2
  have hI : I.card ≤ n^k := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ I
  have H : (I.biUnion E).card < (univ : Finset (Fin n → V)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    apply lt_of_le_of_lt _ h
    refine card_biUnion_le.trans ((sum_le_sum hE).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hI
  obtain ⟨f,_,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card H
  refine ⟨f,fun g hg => ?_⟩
  by_contra! hR
  exact hf (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩,
    mem_filter.mpr ⟨mem_univ _, hR⟩⟩)

end ThetaCube
