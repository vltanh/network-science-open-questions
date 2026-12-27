module

public import Arms.Minimum

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [MetricSpace X] {p : X} {n : ℕ}
  {O U : Set X} {F : Fin n → Set X}

theorem inner (h : U ∈ 𝓝 p) (s : closure U ⊆ O) :
    frontier U ⊆ O \ {p} :=
  fun x v => ⟨s v.1, fun e => v.2 ((show x = p from e).symm ▸ mem_interior_iff_mem_nhds.mpr h)⟩

theorem whole (h : U ∈ 𝓝 p) (s : closure U ⊆ O)
    (c : ∀ i, IsPreconnected (F i)) (e : frontier U = ⋃ i, F i)
    {i : Fin n} {x : X} (m : x ∈ F i) :
    F i ⊆ Chamber p O x := by
  apply (c i).subset_connectedComponentIn m
  exact (subset_iUnion F i).trans (e ▸ inner h s)

/-- Distinct pieces of an optimal frontier lie in distinct chambers. See `lem:separation`. -/
theorem separation {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {p : X} {n : ℕ} {O U : Set X} {F : Fin n → Set X}
    (op : IsOpen O) (lo : Floor False p n O) (h : U ∈ 𝓝 p) (s : closure U ⊆ O)
    (c : ∀ i, IsPreconnected (F i)) (e : frontier U = ⋃ i, F i) :
    ∀ i j, i ≠ j → ∀ x ∈ F i, Disjoint (Chamber p O x) (F j) := by
  intro i j ne x hx
  refine disjoint_left.mpr fun y a b => ?_
  obtain ⟨K, sub, cl, con, xk, yk⟩ := bridge (op.sdiff isClosed_singleton) a
  have so : U ⊆ O := subset_closure.trans s
  by_cases eq : x = y
  · have m : x ∈ frontier U := by rw [e]; exact mem_iUnion.mpr ⟨i, hx⟩
    exact collapse lo (U := U) (V := U) ⟨h, False.elim⟩ so c e isPreconnected_singleton
      (union_eq_self_of_subset_right (singleton_subset_iff.mpr m)).symm ne
      ⟨x, rfl, hx⟩ ⟨y, eq.symm, b⟩
  obtain ⟨V, t, r, v⟩ := enlarge con cl ⟨x, xk, y, yk, eq⟩ U
  have m : V ∈ 𝓝 p := Filter.mem_of_superset (Filter.inter_mem h
    (cl.isOpen_compl.mem_nhds (fun z => (sub z).2 rfl))) r
  exact collapse lo ⟨m, False.elim⟩ (t.trans (union_subset so
    (sub.trans sdiff_subset))) c e con.2 v ne ⟨x, xk, hx⟩ ⟨y, yk, b⟩

end Arms
