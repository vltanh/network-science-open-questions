module

public import FactorObstructions.Primitive

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

def IsBridge (G : Graph V E) (e : E) : Prop := ∃ S, G.cut S = {e}

noncomputable def bridges (G : Graph V E) := univ.filter G.IsBridge

def Together (G : Graph V E) (u v : V) :=
  ∀ S, (G.cut S).card ≤ 1 → (u ∈ S ↔ v ∈ S)

/-- Vertex class after deleting all bridges. -/
noncomputable def block (G : Graph V E) (v : V) := univ.filter (G.Together v)

noncomputable def blocks (G : Graph V E) := univ.image G.block

noncomputable def leaves (G : Graph V E) :=
  G.blocks.filter fun S => (G.cut S).card = 1

omit [Fintype V] in
lemma mem_bridges : e ∈ G.bridges ↔ G.IsBridge e := by simp [bridges]

lemma mem_block : v ∈ G.block u ↔ G.Together u v := by simp [block]

lemma block_self (G : Graph V E) (v : V) : v ∈ G.block v :=
  mem_block.mpr fun _ _ => Iff.rfl

lemma block_mem (G : Graph V E) (v : V) : G.block v ∈ G.blocks :=
  mem_image.mpr ⟨v,mem_univ _,rfl⟩

lemma block_eq (hv : v ∈ G.block u) : G.block u = G.block v := by
  have ht := mem_block.mp hv
  ext w
  rw [mem_block,mem_block]
  exact ⟨fun hw S h => (ht S h).symm.trans (hw S h),fun hw S h => (ht S h).trans (hw S h)⟩

lemma blocks_nonempty (hs : S ∈ G.blocks) : S.Nonempty := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hs
  exact ⟨v,G.block_self v⟩

lemma blocks_eq (hs : S ∈ G.blocks) (hv : v ∈ S) : S = G.block v := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hs
  exact block_eq hv

lemma member_iff (hs : S ∈ G.blocks) : v ∈ S ↔ G.block v = S := by
  refine ⟨fun hv => (blocks_eq hs hv).symm,?_⟩
  rintro rfl
  exact G.block_self v

lemma same_side (hs : S ∈ G.blocks) (hu : u ∈ S) (hv : v ∈ S) {T : Finset V}
    (hc : (G.cut T).card ≤ 1) : u ∈ T ↔ v ∈ T := by
  rw [blocks_eq hs hu] at hv
  exact mem_block.mp hv T hc

lemma different (h : G.block u ≠ G.block v) :
    ∃ T : Finset V, (G.cut T).card ≤ 1 ∧ u ∈ T ∧ v ∉ T := by
  have hn : ¬G.Together u v := fun h' => h (block_eq (mem_block.mpr h'))
  unfold Together at hn
  obtain ⟨T,hc,ht⟩ := not_forall.mp hn |>.imp fun _ hh => not_imp.mp hh
  by_cases hu : u ∈ T
  · exact ⟨T,hc,hu,fun hv => ht (iff_of_true hu hv)⟩
  exact ⟨Tᶜ,by rw [complement]; exact hc,mem_compl.mpr hu,
    fun hh => ht (iff_of_false hu (mem_compl.mp hh))⟩

lemma bridge_iff : G.IsBridge e ↔ G.block (G.left e) ≠ G.block (G.right e) := by
  constructor
  · rintro ⟨S,hs⟩ he
    have hh : e ∈ G.cut S := hs.symm ▸ mem_singleton_self _
    exact mem_cut.mp hh (same_side (G.block_mem _) (G.block_self _)
      (he.symm ▸ G.block_self _) (by simp [hs]))
  intro h
  obtain ⟨T,hc,hl,hr⟩ := different h
  have he : e ∈ G.cut T := mem_cut.mpr (fun hi => hr (hi.mp hl))
  refine ⟨T,?_⟩
  ext a
  rw [mem_singleton]
  exact ⟨fun ha => card_le_one.mp hc _ ha _ he,fun ha => ha.symm ▸ he⟩

lemma cut_bridge (hs : S ∈ G.blocks) (he : e ∈ G.cut S) : e ∈ G.bridges := by
  rw [mem_bridges,bridge_iff]
  apply fun h => mem_cut.mp he ?_
  rw [member_iff hs,member_iff hs,h]

lemma block_partition (G : Graph V E) (f : V → ℕ) :
    (∑ S ∈ G.blocks, ∑ v ∈ S, f v) = ∑ v, f v := by
  have hs (S) (h : S ∈ G.blocks) : (∑ v ∈ S, f v) =
      ∑ v with G.block v = S, f v := by
    have he : S = univ.filter fun v => G.block v = S := by
      ext v
      simp [member_iff h]
    rw [← he]
  rw [sum_congr rfl hs]
  exact sum_fiberwise_of_maps_to (fun v _ => G.block_mem v) _

end FactorObstructions.Graph
