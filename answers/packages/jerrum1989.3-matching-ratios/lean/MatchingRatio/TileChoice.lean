module

public import MatchingRatio.TileBridge

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

theorem tile_partner (g : Pairs G) (m : M ∈ tiles G S) (xs : x ∈ S) :
    ∃ y ∈ S, ({x,y} : Finset V) ∈ M := by
  have p := (tile_free m x).not.mpr (not_not.mpr xs)
  unfold free at p
  push Not at p
  obtain ⟨e,he,xe⟩ := p
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (g _ (tile_sub m he))
  simp only [mem_insert,mem_singleton] at xe
  rcases xe with rfl|rfl
  · exact ⟨v,in_cover m he (mem_insert_of_mem (mem_singleton_self _)),he⟩
  exact ⟨u,in_cover m he (mem_insert_self _ _),by rwa [pair_comm]⟩

theorem count_force (g : Pairs G) (xs : x ∈ S) (ys : y ∈ S) (e : ({x,y} : Finset V) ∈ G)
    (force : ∀ z ∈ S, ({x,z} : Finset V) ∈ G → z = y) :
    count G S = count G (S \ {x,y}) := by
  rw [← count_using e xs ys,count,filter_eq_self.mpr]
  intro M m
  obtain ⟨z,zs,ez⟩ := tile_partner g m xs
  rwa [← force _ zs (tile_sub m ez)]

theorem count_choice (g : Pairs G) (xs : x ∈ S) (us : u ∈ S) (vs : v ∈ S)
    (e : ({x,u} : Finset V) ∈ G) (f : ({x,v} : Finset V) ∈ G) (ne : u ≠ v)
    (choice : ∀ z ∈ S, ({x,z} : Finset V) ∈ G → z = u ∨ z = v) :
    count G S = count G (S \ {x,u}) + count G (S \ {x,v}) := by
  rw [count_split e xs us]
  have xv : x ≠ v := by rintro rfl; simpa using g _ f
  have ve : ({x,v} : Finset V) ≠ {x,u} := by
    intro eq
    have : v ∈ ({x,u} : Finset V) := eq ▸ (show v ∈ ({x,v} : Finset V) by simp)
    simp [xv.symm,ne.symm] at this
  rw [count_force (g.subset (erase_subset _ _)) xs vs (mem_erase.mpr ⟨ve,f⟩),
    count_absent G (show ¬ ({x,u} : Finset V) ⊆ S \ {x,v} from fun h =>
      (mem_sdiff.mp (h (mem_insert_self _ _))).2 (by simp))]
  intro z zs ez
  obtain ⟨zn,zg⟩ := mem_erase.mp ez
  exact (choice _ zs zg).resolve_left (fun eq => zn (by rw [eq]))

end MatchingRatio
