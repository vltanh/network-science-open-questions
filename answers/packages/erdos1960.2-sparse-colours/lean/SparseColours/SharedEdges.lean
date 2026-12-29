module

public import SparseColours.Polygon

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} {n m k l : ℕ} {S T U : Pattern V} {z : Word V}
variable [NeZero l] {f g : ZMod l ↪ V}

def vertices (f : ZMod l ↪ V) : Finset V := univ.image f

lemma vertices_size (f : ZMod l ↪ V) : (vertices f).card = l := by
  rw [vertices,card_image_of_injective _ f.injective,card_univ,ZMod.card]

lemma vertices_mem {v : V} {a : Finset V} (ha : a ∈ polygon f) (hv : v ∈ a) :
    v ∈ vertices f := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  simp only [side,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)

lemma shared_vertices (hl : 3 ≤ l) (hf : U ⊆ polygon f) (hg : U ⊆ polygon g)
    (hk : 0 < U.card) (hk' : U.card < l) :
    U.card+1 ≤ #{i | g i ∈ vertices f} := by
  let J := univ.filter fun i => side g i ∈ U
  let H := univ.filter fun i => g i ∈ vertices f
  have hJ : J.image (side g) = U := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi).2
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hg ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,ha⟩)
  have h₀ : J.card = U.card := by
    rw [← hJ,card_image_of_injective _ (side_inj hl _)]
  have h₁ : J ⊆ H := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,vertices_mem (hf (mem_filter.mp hi).2) (by simp [side])⟩
  change _ ≤ H.card
  by_contra! hh
  have h₂ : J = H := eq_of_subset_of_card_le h₁ (by omega)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < J.card by omega)
  have h₃ : J = univ := by
    apply eq_univ_iff_forall.mpr
    apply shift_induction u hu
    intro i hi
    rw [h₂]
    exact mem_filter.mpr ⟨mem_univ _,vertices_mem (hf (mem_filter.mp hi).2) (by simp [side])⟩
  rw [h₃,card_univ,ZMod.card] at h₀
  omega

variable [Fintype V]

def extensions (l : ℕ) [NeZero l] (U : Pattern V) : Finset (ZMod l ↪ V) :=
  univ.filter fun g => U ⊆ polygon g

lemma full_extensions (hl : 3 ≤ l) (f : ZMod l ↪ V) :
    (extensions l (polygon f)).card ≤ l^2 := by
  let K := vertices f
  have h (g : ZMod l ↪ V) (hg : g ∈ extensions l (polygon f)) : polygon f = polygon g :=
    eq_of_subset_of_card_le (mem_filter.mp hg).2 (by rw [polygon_size hl,polygon_size hl])
  refine le_trans (card_le_card_of_injOn (s:=extensions l (polygon f)) (t:=K ×ˢ K)
    (fun g => (g 0,g 1)) ?_ ?_) ?_
  · intro g hg
    have he := h g hg
    have ht := in_side g 0
    rw [← he] at ht
    change (g 0,g 1) ∈ K ×ˢ K
    exact mem_product.mpr ⟨vertices_mem ht (by simp [side]),vertices_mem ht (by simp [side])⟩
  · intro g hg g' hg' he
    exact polygon_unique hl ((h g hg).symm.trans (h g' hg')) (congrArg Prod.fst he)
      (congrArg Prod.snd he)
  · simp [K,vertices_size,pow_two]

end SparseColours.Occ
