module

public import SparseColours.FixedBlockDefs
public import Mathlib.Data.Fintype.Perm

/-! Counting equal-sized blocks by ordering the blocks and their vertices. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {V : Type} [Fintype V] {b u : ℕ}

theorem blocks_size {F : Finset (Finset V)} (h : F ∈ blocks V b u) :
    Fintype.card V = u*b := by
  obtain ⟨_,hF,hU,hD,hS⟩ := mem_filter.mp h
  have hd : (F : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hA _ hB => hD _ hA _ hB
  rw [← card_univ,← hU,card_biUnion hd,← hF]
  exact sum_const_nat hS

theorem block_edges_size {F : Finset (Finset V)} (h : F ∈ blocks V b u) :
    (blockEdges F).card = u * b.choose 2 := by
  obtain ⟨_,hF,_,hD,hS⟩ := mem_filter.mp h
  unfold blockEdges
  rw [card_biUnion]
  · rw [← hF]
    exact sum_const_nat fun A hA => by rw [card_powersetCard,hS A hA]
  · intro A hA B hB hne
    refine disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨ha,hs⟩ := mem_powersetCard.mp he
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < e.card)
    exact disjoint_left.mp (hD A hA B hB hne) (ha hx) ((mem_powersetCard.mp hf).1 hx)

private def enumerate {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    (h : Function.Injective f) : α ≃ ↥(univ.image f) := by
  refine Equiv.ofBijective (fun i => ⟨f i,mem_image_of_mem f (mem_univ i)⟩) ⟨?_,?_⟩
  · exact fun _ _ he => h (congrArg Subtype.val he)
  · intro x
    obtain ⟨i,_,hi⟩ := mem_image.mp x.property
    exact ⟨i,Subtype.ext hi⟩

private lemma enum_image {α β : Type} [Fintype α] [DecidableEq β] {S : Finset β}
    (e : α ≃ S) : (univ.image fun i => (e i).val) = S := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (e i).property
  · intro h
    obtain ⟨i,hi⟩ := e.surjective ⟨x,h⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

/-- A partition with a linear ordering of its blocks and a linear ordering
of the vertices in each block. -/
private abbrev Ordered (V : Type) [Fintype V] (b u : ℕ) :=
  Σ F : blocks V b u, Σ E : Fin u ≃ F.val, ∀ i : Fin u, Fin b ≃ (E i).val

private def flatten (p : Ordered V b u) : Fin u × Fin b ≃ V := by
  refine Equiv.ofBijective (fun ij => (p.2.2 ij.1 ij.2).val)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩)
  · intro x
    have hx : x ∈ p.1.val.biUnion id := by
      rw [(mem_filter.mp p.1.property).2.2.1]
      exact mem_univ _
    obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi⟩ := p.2.1.surjective ⟨A,hA⟩
    have hx' : x ∈ (p.2.1 i).val := by rw [hi]; exact hxA
    obtain ⟨j,hj⟩ := (p.2.2 i).surjective ⟨x,hx'⟩
    exact ⟨(i,j),congrArg Subtype.val hj⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,blocks_size p.1.property]

private def row (e : Fin u × Fin b ≃ V) (i : Fin u) :=
  univ.image fun j => e (i,j)

private lemma row_flatten (p : Ordered V b u) (i : Fin u) :
    row (flatten p) i = (p.2.1 i).val := enum_image (p.2.2 i)

private lemma recover (p : Ordered V b u) :
    univ.image (row (flatten p)) = p.1.val := by
  rw [show row (flatten p) = fun i => (p.2.1 i).val from funext (row_flatten p)]
  exact enum_image p.2.1

private lemma flatten_injective : Function.Injective (flatten (V:=V) (b:=b) (u:=u)) := by
  rintro ⟨F,E,f⟩ ⟨G,H,g⟩ h
  have hF : F = G := Subtype.ext (by
    rw [← recover ⟨F,E,f⟩,h,recover])
  subst G
  have hE : E = H := by
    ext i : 1
    exact Subtype.ext (by rw [← row_flatten ⟨F,E,f⟩ i,h,row_flatten])
  subst H
  have hf : f = g := by
    funext i
    ext j : 1
    exact Subtype.ext (Equiv.congr_fun h (i,j))
  subst g
  rfl

omit [Fintype V] in
private lemma row_inj (e : Fin u × Fin b ≃ V) (i : Fin u) :
    Function.Injective (fun j => e (i,j)) := by
  intro j k he
  exact congrArg Prod.snd (e.injective he)

omit [Fintype V] in
private lemma row_disjoint (e : Fin u × Fin b ≃ V) {i k : Fin u} (hne : i ≠ k) :
    Disjoint (row e i) (row e k) := by
  refine disjoint_left.mpr ?_
  intro x hi hk
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  obtain ⟨l,_,hl⟩ := mem_image.mp hk
  exact hne (congrArg Prod.fst (e.injective hl.symm))

omit [Fintype V] in
private lemma rows_inj (e : Fin u × Fin b ≃ V) (hb : 1 ≤ b) :
    Function.Injective (row e) := by
  intro i k he
  by_contra hne
  let j : Fin b := ⟨0,hb⟩
  have hx : e (i,j) ∈ row e i := mem_image_of_mem _ (mem_univ j)
  exact disjoint_left.mp (row_disjoint e hne) hx (he ▸ hx)

private lemma rows_mem (e : Fin u × Fin b ≃ V) (hb : 1 ≤ b) :
    univ.image (row e) ∈ blocks V b u := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ (rows_inj e hb),card_univ,Fintype.card_fin]
  · apply eq_univ_of_forall
    intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective x
    exact mem_biUnion.mpr ⟨row e i,mem_image_of_mem _ (mem_univ i),
      mem_image_of_mem (fun j => e (i,j)) (mem_univ j)⟩
  · intro A hA B hB hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨k,_,rfl⟩ := mem_image.mp hB
    exact row_disjoint e (fun h => hn (congrArg (row e) h))
  · intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    rw [row,card_image_of_injective _ (row_inj e i),card_univ,Fintype.card_fin]

private lemma flatten_surjective (hb : 1 ≤ b) :
    Function.Surjective (flatten (V:=V) (b:=b) (u:=u)) := by
  intro e
  refine ⟨⟨⟨_,rows_mem e hb⟩,enumerate (row e) (rows_inj e hb),
    fun i => enumerate (fun j => e (i,j)) (row_inj e i)⟩,?_⟩
  ext ⟨i,j⟩
  rfl

private lemma ordered_count (V : Type) [Fintype V] (b u : ℕ) :
    Fintype.card (Ordered V b u) = (blocks V b u).card * (b.factorial^u * u.factorial) := by
  unfold Ordered
  rw [Fintype.card_sigma,← Fintype.card_coe (blocks V b u),← card_univ]
  apply sum_const_nat
  intro F _
  have hF : Fintype.card F.val = u := by
    rw [Fintype.card_coe,(mem_filter.mp F.property).2.1]
  have e := Fintype.equivOfCardEq ((Fintype.card_fin u).trans hF.symm)
  have he : Fintype.card (Fin u ≃ F.val) = u.factorial := by
    rw [Fintype.card_equiv e,Fintype.card_fin]
  rw [Fintype.card_sigma,mul_comm,← he,← card_univ]
  apply sum_const_nat
  intro E _
  have hcard (i : Fin u) : Fintype.card (Fin b ≃ (E i).val) = b.factorial := by
    have hi : Fintype.card (Fin b) = Fintype.card (E i).val := by
      rw [Fintype.card_fin,Fintype.card_coe,(mem_filter.mp F.property).2.2.2.2 _ (E i).property]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hi),Fintype.card_fin]
  simp only [Fintype.card_pi,hcard,prod_const,card_univ,Fintype.card_fin]

theorem blocks_count (V : Type) [Fintype V] (b u : ℕ) (hb : 1 ≤ b)
    (h : Fintype.card V = u*b) :
    (blocks V b u).card * (b.factorial^u * u.factorial) = (Fintype.card V).factorial := by
  let e : Fin u × Fin b ≃ V := Fintype.equivOfCardEq (by simp [h])
  rw [← ordered_count,Fintype.card_congr
    (Equiv.ofBijective flatten ⟨flatten_injective,flatten_surjective hb⟩),Fintype.card_equiv e,
    Fintype.card_congr e]

end SparseColours.Fixed
