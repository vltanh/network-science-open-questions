module

public import Arms.Trim

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
  {G B O C : Set X}

omit [LocallyConnectedSpace X] in
theorem attached_inside {U : Set X} {x z : X} (xU : x ∈ U)
    (cl : z ∈ closure (connectedComponentIn U x)) (sz : z ∈ O) (s : U ⊆ O) :
    z ∈ connectedComponentIn O x := by
  have con := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
    (insert_subset cl subset_closure)
  exact con.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn xU))
    (insert_subset sz ((connectedComponentIn_subset _ _).trans s)) (mem_insert _ _)

theorem covered (h : Approach p G B) (m : O ∈ 𝓝 p) (cl : p ∈ closure (B ∩ C)) :
    ∃ y ∈ G ∩ O, p ∈ closure ((B ∩ C) ∩ connectedComponentIn (G ∩ O) y) := by
  obtain ⟨g, np, sb, cb, _, cuts⟩ := h
  obtain ⟨b, bB⟩ := cb.1
  have pb : p ≠ b := fun e => np (e.symm ▸ sb bB)
  obtain ⟨W, wm, op, sub, n, K, pre, cover⟩ := cuts (O \ {b})
    (Filter.inter_mem m (isClosed_singleton.isOpen_compl.mem_nhds pb))
  have bw : b ∉ W := fun q => (sub (subset_closure q)).2 rfl
  let a := fun i => if t : (K i).Nonempty then t.some else p
  let D := fun i => connectedComponentIn (G ∩ O) (a i)
  have reach : ∀ x ∈ W ∩ (B ∩ C), ∃ i, x ∈ D i := by
    rintro x ⟨wx, bx, _⟩
    have xw : x ∈ G ∩ W := ⟨sb bx, wx⟩
    let U := connectedComponentIn (G ∩ W) x
    have u : IsOpen U := (g.inter op).connectedComponentIn
    obtain ⟨z, v⟩ := crosses cb.2 bx bB (show x ∈ U from mem_connectedComponentIn xw)
      (fun t => bw (connectedComponentIn_subset _ _ t).2)
    have bz : z ∈ B := v.1.1
    have f := rim_sub _ _ v
    have nz : z ∉ U := fun t => f.2 (u.interior_eq.symm ▸ t)
    have wz : z ∈ closure W :=
      closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_right) f.1
    have zw : z ∉ W := fun w => nz (attached_inside xw f.1 ⟨sb bz, w⟩ Subset.rfl)
    obtain ⟨i, ki⟩ := mem_iUnion.mp (cover ⟨bz, wz, fun t => zw (interior_subset t)⟩)
    have ai : a i ∈ K i := by
      simp only [a, dite_eq_left (nonempty_of_mem ki)]
      exact Set.Nonempty.some_mem _
    have zd : z ∈ D i :=
      (pre i).1.subset_connectedComponentIn ai
        ((pre i).2.trans (inter_subset_inter_right _ sdiff_subset)) ki
    have zo : z ∈ connectedComponentIn (G ∩ O) x :=
      attached_inside xw f.1 ⟨sb bz, (sub wz).1⟩
        (inter_subset_inter_right _ (subset_closure.trans (sub.trans sdiff_subset)))
    exact ⟨i, by rw [show D i = connectedComponentIn (G ∩ O) z from connectedComponentIn_eq zd,
      ← connectedComponentIn_eq zo]; exact mem_connectedComponentIn ⟨sb bx, (sub (subset_closure wx)).1⟩⟩
  have seed : p ∈ closure (⋃ i, ((B ∩ C) ∩ D i)) := by
    refine closure_mono (s := W ∩ (B ∩ C)) ?_ (op.inter_closure ⟨mem_of_mem_nhds wm, cl⟩)
    intro x hx
    obtain ⟨i, m⟩ := reach x hx
    exact mem_iUnion.mpr ⟨i, hx.2, m⟩
  rw [closure_iUnion_of_finite, mem_iUnion] at seed
  obtain ⟨i, yes⟩ := seed
  obtain ⟨x, _, _, xi⟩ := mem_closure_iff.mp yes univ isOpen_univ (mem_univ _)
  exact ⟨a i, connectedComponentIn_nonempty_iff.mp ⟨x, xi⟩, yes⟩

end Arms
