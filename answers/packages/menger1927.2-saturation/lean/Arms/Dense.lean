module

public import Arms.Links

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


open Cardinal
variable {X : Type} [MetricSpace X] {K D : Set X}

theorem residual (c : IsConnected K) (d : K.Nontrivial) (b : D.Countable) :
    K ⊆ closure (K \ D) := by
  intro x xk
  obtain ⟨y, yk, ne⟩ := d.exists_ne x
  let f := fun z => dist x z
  have iv := c.2.intermediate_value xk yk
    (show ContinuousOn f K from (continuous_const.dist continuous_id).continuousOn)
  refine Metric.mem_closure_iff.mpr fun ε pos => ?_
  let δ := min ε (dist x y)
  have hδ : 0 < δ := lt_min pos (dist_pos.mpr ne.symm)
  have extra : ¬ Ioo 0 δ ⊆ f '' D := by
    intro sub
    have t : #(Ioo 0 δ) ≤ ℵ₀ := mk_le_aleph0_iff.mpr ((b.image f).mono sub)
    rw [mk_Ioo_real hδ] at t
    exact aleph0_lt_continuum.not_ge t
  obtain ⟨r, ⟨pr, rs⟩, miss⟩ := not_subset.mp extra
  have hx : f x = 0 := dist_self _
  obtain ⟨z, zk, zr⟩ := iv (show r ∈ Icc (f x) (f y)
    from ⟨hx.symm ▸ pr.le, rs.le.trans (min_le_right _ _)⟩)
  exact ⟨z, ⟨zk, fun zd => miss ⟨z, zd, zr⟩⟩, zr.trans_lt (rs.trans_le (min_le_left _ _))⟩

theorem closure_change {S T : Set X} (cl : IsClosed K) (h : S \ K ⊆ T)
    (v : T ⊆ S ∪ K) (w : K ⊆ closure T) : closure T = closure S ∪ K := by
  refine Subset.antisymm ((closure_mono v).trans ?_) (union_subset ?_ w)
  · rw [closure_union, cl.closure_eq]
  · refine isClosed_closure.closure_subset_iff.mpr fun x xs => ?_
    by_cases xk : x ∈ K
    · exact w xk
    · exact subset_closure (h ⟨xs, xk⟩)

/-- Insert a closed connected bridge into the frontier by a dense trace. See `lem:enlarge`. -/
theorem enlarge {X : Type} [MetricSpace X] [SecondCountableTopology X]
    {K : Set X} (c : IsConnected K) (cl : IsClosed K) (d : K.Nontrivial) (U : Set X) :
    ∃ V, V ⊆ U ∪ K ∧ U \ K ⊆ V ∧ frontier V = frontier U ∪ K := by
  obtain ⟨D, b, sub, den⟩ := TopologicalSpace.exists_countable_dense_subset K
  let V := (U \ K) ∪ D
  have t : V ⊆ U ∪ K := union_subset_union sdiff_subset sub
  have r : U \ K ⊆ V := subset_union_left
  have w : K ⊆ closure V := den.trans (closure_mono subset_union_right)
  have w' : K ⊆ closure Vᶜ :=
    (residual c d b).trans (closure_mono fun _ h v => v.elim (fun g => g.2 h.1) h.2)
  have r' : Uᶜ \ K ⊆ Vᶜ := fun _ h v => (t v).elim h.1 h.2
  have t' : Vᶜ ⊆ Uᶜ ∪ K := by
    intro x h
    by_cases m : x ∈ K
    · exact Or.inr m
    · exact Or.inl (fun e => h (r ⟨e, m⟩))
  refine ⟨V, t, r, ?_⟩
  rw [frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure,
    closure_change cl r t w, closure_change cl r' t' w', inter_union_distrib_right]

end Arms
