module

public import Arms.Sides

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [MetricSpace X] [LocallyConnectedSpace X]
  {p : X} {O : Set X} {n : ℕ}

theorem matched (atp : At False p n) (op : IsOpen O) (pc : p ∈ O) (c : IsPreconnected O)
    (x : Fin n → X) (m : ∀ i, x i ∈ O \ {p})
    (d : ∀ i j, i ≠ j → Disjoint (Chamber p O (x i)) (Chamber p O (x j)))
    (W : Set X) (w : W ∈ 𝓝 p) :
    ∃ U, allowed False p U ∧ U ⊆ W ∧
      frontier U ⊆ ⋃ i, Chamber p O (x i) ∧
      ∀ i, IsPreconnected (rim (insert p (Chamber p O (x i))) U) := by
  let C := fun i => Chamber p O (x i)
  have miss : p ∉ range x := by
    rintro ⟨i, e⟩
    exact (m i).2 e
  have v : (O ∩ W) \ range x ∈ 𝓝 p := Filter.inter_mem
    (Filter.inter_mem (op.mem_nhds pc) w) ((finite_range x).isClosed.isOpen_compl.mem_nhds miss)
  obtain ⟨U, h, s, F, pre, e⟩ := cut_small atp v
  have so := s.trans (sdiff_subset.trans inter_subset_left)
  have pieces : ∀ i, ∃ j, (C i ∩ F j).Nonempty := by
    intro i
    obtain ⟨z, a, b⟩ := hit op pc c (m i) h.1
      (fun q => (s (subset_closure q)).2 (mem_range_self _))
    rw [e, mem_iUnion] at b
    obtain ⟨j, fj⟩ := b
    exact ⟨j, z, a, fj⟩
  choose g hg using pieces
  have sub : ∀ i, F (g i) ⊆ C i := by
    intro i
    obtain ⟨z, a, b⟩ := hg i
    rw [show C i = Chamber p O z from connectedComponentIn_eq a]
    exact whole h.1 so pre e b
  have inj : Injective g := by
    intro i j eq
    by_contra ne
    obtain ⟨z, a, b⟩ := hg i
    exact disjoint_left.mp (d i j ne) a (sub j (eq ▸ b))
  have pick : ∀ z ∈ frontier U, ∃ j, z ∈ F (g j) := by
    intro z hz
    rw [e, mem_iUnion] at hz
    obtain ⟨k, m⟩ := hz
    obtain ⟨j, rfl⟩ := Finite.surjective_of_injective inj k
    exact ⟨j, m⟩
  refine ⟨U, h, subset_closure.trans (s.trans (sdiff_subset.trans inter_subset_right)), ?_, ?_⟩
  · intro z hz
    obtain ⟨j, b⟩ := pick z hz
    exact mem_iUnion.mpr ⟨j, sub j b⟩
  intro i
  have eq : C i ∩ frontier U = F (g i) := by
    refine Subset.antisymm ?_ (subset_inter (sub i) (by rw [e]; exact subset_iUnion _ _))
    rintro z ⟨a, b⟩
    obtain ⟨j, t⟩ := pick z b
    have ij : i = j := by
      by_contra ne
      exact disjoint_left.mp (d i j ne) a (sub j t)
    exact ij.symm ▸ t
  rw [trace_chamber op h.1]
  exact eq.symm ▸ pre (g i)

end Arms
