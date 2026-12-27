module

public import Arms.Separation

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [MetricSpace X] [LocallyConnectedSpace X]
  {p x y : X} {O U : Set X} {n : ℕ}

omit [LocallyConnectedSpace X] in
theorem same {z : X} (a : z ∈ Chamber p O x) (b : z ∈ Chamber p O y) :
    Chamber p O x = Chamber p O y :=
  (connectedComponentIn_eq a).trans (connectedComponentIn_eq b).symm

theorem attached (op : IsOpen O) (pc : p ∈ O) (c : IsPreconnected O)
    (m : x ∈ O \ {p}) : IsPreconnected (insert p (Chamber p O x)) := by
  let C := Chamber p O x
  have oc : IsOpen C := (op.sdiff isClosed_singleton).connectedComponentIn
  have pre : IsPreconnected C := isPreconnected_connectedComponentIn
  have mx : x ∈ C := mem_connectedComponentIn m
  refine pre.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  by_contra miss
  have cov : O ⊆ C ∪ (O \ closure C) := by
    intro z zo
    by_cases zc : z ∈ closure C
    · have zp : z ∈ O \ {p} := ⟨zo, fun e => miss ((show z = p from e) ▸ zc)⟩
      have sub : insert z C ⊆ C :=
        (pre.subset_closure (subset_insert _ _) (insert_subset zc subset_closure)).subset_connectedComponentIn
          (mem_insert_of_mem _ mx)
          (insert_subset zp (connectedComponentIn_subset _ _))
      exact Or.inl (sub (mem_insert _ _))
    · exact Or.inr ⟨zo, zc⟩
  have all := c.subset_left_of_subset_union oc (op.sdiff isClosed_closure)
    (disjoint_left.mpr fun _ a b => b.2 (subset_closure a)) cov ⟨x, m.1, mx⟩
  exact miss (subset_closure (all pc))

theorem trace_chamber (op : IsOpen O) (h : U ∈ 𝓝 p) (x : X) :
    rim (insert p (Chamber p O x)) U = Chamber p O x ∩ frontier U := by
  refine Subset.antisymm (fun z m => ⟨?_, rim_sub _ _ m⟩) ?_
  · exact m.1.1.resolve_left fun e => (rim_sub _ _ m).2
      ((show z = p from e).symm ▸ mem_interior_iff_mem_nhds.mpr h)
  · have t : Chamber p O x ∩ (univ : Set X) ⊆ insert p (Chamber p O x) :=
      inter_subset_left.trans (subset_insert _ _)
    rw [← rim_univ U]
    exact rim_restrict (op.sdiff isClosed_singleton).connectedComponentIn t

theorem hit (op : IsOpen O) (pc : p ∈ O) (c : IsPreconnected O)
    (m : x ∈ O \ {p}) (h : U ∈ 𝓝 p) (v : x ∉ U) :
    (Chamber p O x ∩ frontier U).Nonempty := by
  rw [← trace_chamber op h]
  exact crosses (attached op pc c m) (mem_insert _ _)
    (mem_insert_of_mem _ (mem_connectedComponentIn m)) (mem_of_mem_nhds h) v

omit [LocallyConnectedSpace X] in
theorem cut_small {o : Prop} (atp : At o p n) (m : O ∈ 𝓝 p) :
    ∃ U, allowed o p U ∧ closure U ⊆ O ∧ Few (frontier U) n := by
  obtain ⟨V, v, cl, s⟩ := exists_mem_nhds_isClosed_subset m
  obtain ⟨W, a, t, f⟩ := atp.2 V v
  exact ⟨W, a, (cl.closure_subset_iff.mpr t).trans s, f⟩

end Arms
