module

public import SparseColours.FixedBlocks
public import SparseColours.SurplusGraph
public import SparseColours.VectorClique

/-! Recovering a partition from its complete graphs and their edges. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {V : Type} [Fintype V] {m b u : ℕ} {F : Finset (Finset V)}
variable {A : Finset V} {v w : V}

namespace Partition

open Occ

omit [Fintype V] in
lemma pair_mem (hv : v ∈ A) (hw : w ∈ A) (hne : v ≠ w) :
    {v,w} ∈ A.powersetCard 2 := by
  refine mem_powersetCard.mpr ⟨?_,card_pair hne⟩
  intro z hz
  rcases mem_insert.mp hz with hz|hz
  · exact hz ▸ hv
  · exact (mem_singleton.mp hz) ▸ hw

lemma covered (hf : F ∈ blocks V b u) (v : V) : ∃ A ∈ F, v ∈ A := by
  have h : v ∈ F.biUnion id := by rw [(mem_filter.mp hf).2.2.1]; exact mem_univ _
  exact mem_biUnion.mp h

lemma inside_block (hf : F ∈ blocks V b u) (ha : A ∈ F) (hv : v ∈ A)
    (he : {v,w} ∈ blockEdges F) : w ∈ A := by
  obtain ⟨B,hB,hp⟩ := mem_biUnion.mp he
  have hs := (mem_powersetCard.mp hp).1
  have hab : A = B := by
    by_contra hn
    exact disjoint_left.mp ((mem_filter.mp hf).2.2.2.1 _ ha _ hB hn) hv
      (hs (mem_insert_self _ _))
  rw [hab]
  exact hs (by simp)

lemma simple (ω : Fresh V m) : Surplus.Simple (edgeBag ω) := by
  have h := (last_distinct ω.val).mpr ω.property
  rw [last_list,add_zero] at h
  exact h

lemma card_keys (ω : Fresh V m) : (keys ω).card = m := by
  rw [keys,card_image_of_injective _ ω.property,card_univ,Fintype.card_fin]

lemma mem_keys {ω : Fresh V m} {e : Finset V} :
    e ∈ keys ω ↔ e ∈ (edgeBag ω).map key := by
  simp only [keys,mem_image,mem_univ,true_and,Multiset.mem_map,edgeBag,
    Multiset.mem_coe,List.mem_ofFn]
  exact ⟨fun ⟨i,he⟩ => ⟨_,⟨i,rfl⟩,he⟩,fun ⟨_,⟨i,hi⟩,he⟩ => ⟨i,(congrArg key hi).trans he⟩⟩

lemma full_inside {ω : Fresh V m} (ha : (insideSet A (edgeBag ω)).card = A.card.choose 2) :
    A.powersetCard 2 ⊆ keys ω := by
  let y := (insideSet A (edgeBag ω)).map key
  have hy : y.Nodup := Multiset.nodup_of_le
    (Multiset.map_le_map (Multiset.filter_le _ _)) (simple ω)
  have he : y.toFinset = A.powersetCard 2 := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp he)
      obtain ⟨_,hl,hr⟩ := Multiset.mem_filter.mp hf
      exact pair_mem hl hr (ends f)
    rw [Multiset.toFinset_card_of_nodup hy,card_powersetCard]
    unfold y
    rw [Multiset.card_map,ha]
  rw [← he]
  exact fun _ h => mem_keys.mpr (Multiset.mem_of_le
    (Multiset.map_le_map (Multiset.filter_le _ _)) (Multiset.mem_toFinset.mp h))

lemma keys_of_cliques (ω : Fresh V m) (h : cliques b u univ (edgeBag ω)) :
    ∃ F ∈ blocks V (b+1) u, keys ω = blockEdges F := by
  obtain ⟨F,hF,hU,hd,hc,he⟩ := h
  have hf : F ∈ blocks V (b+1) u :=
    mem_filter.mpr ⟨mem_univ _,hF,hU,hd,fun _ ha => (hc _ ha).1⟩
  refine ⟨F,hf,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro e he
    obtain ⟨A,hA,ha⟩ := mem_biUnion.mp he
    exact full_inside (by rw [(hc _ hA).1,(hc _ hA).2]) ha
  rw [block_edges_size hf,card_keys]
  simpa [Surplus.inside_all,edgeBag] using he.le

end Partition

/-- A vertex and its neighbours determine its block. -/
theorem unique_blocks {F G : Finset (Finset V)} (hf : F ∈ blocks V b u)
    (hg : G ∈ blocks V b u) (hb : 2 ≤ b) (h : blockEdges F = blockEdges G) : F = G := by
  obtain ⟨hf',_,_,hsize⟩ := (mem_filter.mp hf).2
  obtain ⟨hg',_,_,hsize'⟩ := (mem_filter.mp hg).2
  refine eq_of_subset_of_card_le ?_ (by omega)
  intro A ha
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by rw [hsize _ ha]; omega)
  obtain ⟨B,hB,hv'⟩ := Partition.covered hg v
  have hsub : A ⊆ B := by
    intro w hw
    by_cases he : v = w
    · exact he ▸ hv'
    apply Partition.inside_block hg hB hv'
    rw [← h]
    exact mem_biUnion.mpr ⟨A,ha,Partition.pair_mem hv hw he⟩
  have heq := eq_of_subset_of_card_le hsub (by rw [hsize _ ha,hsize' _ hB])
  exact heq.symm ▸ hB

end SparseColours.Fixed
