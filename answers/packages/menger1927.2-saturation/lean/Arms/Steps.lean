module

public import Arms.Ports

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


open Metric
variable {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X} {G B : Set X}

/-- At an anchor, the chosen component still approaches p through B.
The last link must be missed by the closure of the next region. -/
structure Stage (p : X) (G B : Set X) where
  U : Set X
  op : IsOpen U
  base : p ∈ U
  z : X
  anchor : z ∈ G ∩ U
  reach : p ∈ closure (B ∩ connectedComponentIn (G ∩ U) z)
  L : Set X
  away : p ∉ closure L

omit [LocallyConnectedSpace X] in
theorem initial (h : Approach p G B) : Nonempty (Stage p G B) := by
  obtain ⟨_, _, sub, c, cl, _⟩ := h
  obtain ⟨z, m⟩ := c.1
  refine ⟨univ, isOpen_univ, mem_univ _, z, ⟨sub m, mem_univ _⟩, ?_, ∅, by simp⟩
  apply closure_mono _ cl
  exact subset_inter Subset.rfl (c.2.subset_connectedComponentIn m
    (subset_inter sub (subset_univ _)))

theorem link_open {U : Set X} {x y : X} (op : IsOpen U)
    (np : p ∉ U) (xy : y ∈ connectedComponentIn U x) :
    ∃ V ⊆ U, IsOpen V ∧ IsConnected V ∧ x ∈ V ∧ y ∈ V ∧ p ∉ closure V := by
  obtain ⟨K, s, c, con, xk, yk⟩ := bridge op xy
  obtain ⟨T, t, cl, sub⟩ := exists_mem_nhds_isClosed_subset
    (c.isOpen_compl.mem_nhds (fun m => np (s m)))
  let V := connectedComponentIn (U \ T) x
  have v : V ⊆ U \ T := connectedComponentIn_subset _ _
  have inc : K ⊆ V := con.2.subset_connectedComponentIn xk
    (fun _ m => ⟨s m, fun z => sub z m⟩)
  refine ⟨V, v.trans sdiff_subset, (op.sdiff cl).connectedComponentIn,
    ⟨⟨x, inc xk⟩, isPreconnected_connectedComponentIn⟩, inc xk, inc yk, fun m => ?_⟩
  obtain ⟨w, b, d⟩ := mem_closure_iff.mp m (interior T) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr t)
  exact (v d).2 (interior_subset b)

theorem advance (h : Approach p G B) (k : ℕ) (s : Stage p G B) :
    ∃ r : Stage p G B,
      closure r.U ⊆ s.U ∩ (closure s.L)ᶜ ∩ ball p (1 / (k + 1 : ℝ)) ∧
      r.L ⊆ G ∩ s.U ∧ IsOpen r.L ∧ IsConnected r.L ∧ s.z ∈ r.L ∧ r.z ∈ r.L := by
  obtain ⟨T, t, cl, sub⟩ := exists_mem_nhds_isClosed_subset (Filter.inter_mem
    (Filter.inter_mem (s.op.mem_nhds s.base) (isClosed_closure.isOpen_compl.mem_nhds s.away))
    (ball_mem_nhds p (by positivity : 0 < 1 / (k + 1 : ℝ))))
  obtain ⟨y, m, reach⟩ := covered h (interior_mem_nhds.mpr t) s.reach
  obtain ⟨w, _, ⟨_, a⟩, b⟩ := mem_closure_iff.mp reach univ isOpen_univ (mem_univ _)
  have uy : G ∩ interior T ⊆ G ∩ s.U :=
    fun _ v => ⟨v.1, (sub (interior_subset v.2)).1.1⟩
  have wb := connectedComponentIn_mono y uy b
  have xy : y ∈ connectedComponentIn (G ∩ s.U) s.z := by
    rw [connectedComponentIn_eq a, ← connectedComponentIn_eq wb]
    exact mem_connectedComponentIn (uy m)
  obtain ⟨L, ls, op, con, xL, yL, out⟩ :=
    link_open (h.1.inter s.op) (fun z => h.2.1 z.1) xy
  have ry : p ∈ closure (B ∩ connectedComponentIn (G ∩ interior T) y) :=
    closure_mono (inter_subset_inter_left _ inter_subset_left) reach
  exact ⟨⟨interior T, isOpen_interior, mem_interior_iff_mem_nhds.mpr t, y, m, ry, L, out⟩,
    (cl.closure_subset_iff.mpr interior_subset).trans sub, ls, op, con, xL, yL⟩

end Arms
