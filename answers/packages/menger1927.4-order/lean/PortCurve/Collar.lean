module

public import PortCurve.Reach

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


variable {X : Type} [MetricSpace X] {A B : Set X}

theorem keep_connected {q : X} (a : IsClosed A) (b : IsClosed B)
    (c : IsConnected (A ∪ B)) (meet : A ∩ B = {q}) : IsConnected A := by
  have m : q ∈ A := (show q ∈ A ∩ B from meet.symm ▸ mem_singleton q).1
  let f := fun x => if x ∈ A then x else q
  have ca : ContinuousOn f A := continuousOn_id.congr fun x h => ite_eq_left h
  have cb : ContinuousOn f B := by
    refine (continuousOn_const (c := q)).congr fun x h => ?_
    by_cases t : x ∈ A
    · exact (ite_eq_left t).trans (show x ∈ ({q} : Set X) from meet ▸ (show x ∈ A ∩ B from ⟨t,h⟩))
    · exact ite_eq_right t
  have img : f '' (A ∪ B) = A := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      by_cases j : y ∈ A
      · simp [f, j]
      · simpa [f, j] using m
    · intro h
      exact ⟨x, Or.inl h, ite_eq_left h⟩
  exact img ▸ c.image f (ca.union_of_isClosed cb a b)

theorem closed_rim (a : IsClosed A) (b : IsClosed B) :
    frontier (A ∩ B) = (frontier A ∩ B) ∪ (A ∩ frontier B) := by
  rw [(a.inter b).frontier_eq, a.frontier_eq, b.frontier_eq, interior_inter]
  ext x
  simp only [mem_inter_iff, mem_union, mem_sdiff]
  tauto

theorem cut_window (P : Set X) (p : X) (fine : ∀ U ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ U ∧
      frontier W ⊆ P ∧ (frontier W).encard ≤ 2) (O : Set X) (o : O ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, IsClosed W ∧ W ⊆ O ∧ frontier W ⊆ P ∧ (frontier W).encard ≤ 2 ∧
      closure (interior W) = W := by
  obtain ⟨K, k, c, i⟩ := exists_mem_nhds_isClosed_subset o
  obtain ⟨U, u, sub, ok, bound⟩ := fine K k
  let W := closure (interior U)
  have low : frontier W ⊆ frontier U := frontier_closure_subset.trans frontier_interior_subset
  refine ⟨W, Filter.mem_of_superset (interior_mem_nhds.mpr u) subset_closure, isClosed_closure,
    (c.closure_subset_iff.mpr (interior_subset.trans sub)).trans i, low.trans ok,
    (encard_mono low).trans bound, Subset.antisymm ?_ ?_⟩
  · exact isClosed_closure.closure_subset_iff.mpr interior_subset
  · exact closure_mono (interior_interior.symm.subset.trans (interior_mono subset_closure))

/-- A piece can be shortened by a collar with one new contact. See `lem:collar`. -/
theorem collar {X : Type} [MetricSpace X] [ConnectedSpace X] (P C : Set X) (p : X)
    (regular : closure (interior C) = C) (cc : IsConnected C) (fin : (frontier C).Finite)
    (port : p ∈ frontier C) (fine : ∀ U ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ U ∧
      frontier W ⊆ P ∧ (frontier W).encard ≤ 2) (O : Set X) (o : O ∈ 𝓝 p) :
    ∃ q ∈ P, q ≠ p ∧ q ∈ interior C ∧ ∃ A B : Set X,
      IsClosed A ∧ IsClosed B ∧ IsConnected A ∧ IsConnected B ∧
      A ⊆ O ∧ A ∪ B = C ∧ A ∩ B = {q} ∧
      frontier A = {p,q} ∧ frontier B = (frontier C \ {p}) ∪ {q} := by
  have c : IsClosed C := regular ▸ isClosed_closure
  have cp := c.frontier_subset port
  have pc : p ∈ closure Cᶜ := by rw [closure_compl]; exact port.2
  obtain ⟨U, u, a⟩ := reaches p (interior C) (fin.subset frontier_interior_subset)
    (regular.symm ▸ cp) port.2
  obtain ⟨V, v, d⟩ := reaches p Cᶜ (by simpa) pc (not_not.mpr cp)
  let T := (frontier C \ {p})ᶜ
  have t : T ∈ 𝓝 p :=
    (show IsClosed (frontier C \ {p}) from fin.sdiff.isClosed).isOpen_compl.mem_nhds
      (fun m => m.2 rfl)
  obtain ⟨W, w, wc, sub, pts, b, reg⟩ := cut_window P p fine _
    (Filter.inter_mem (Filter.inter_mem u v) (Filter.inter_mem t o))
  obtain ⟨q, qw, qin⟩ := a W w ((sub.trans inter_subset_left).trans inter_subset_left)
  obtain ⟨r, rw', rout⟩ := d W w ((sub.trans inter_subset_left).trans inter_subset_right)
  have qne : q ≠ p := fun e => port.2 (e ▸ qin)
  have neq : q ≠ r := fun e => rout (e ▸ interior_subset qin)
  have unique : C ∩ frontier W = {q} := by
    ext x
    refine ⟨fun h => ?_, ?_⟩
    · rcases pair_bound b qw rw' neq h.2 with e | e
      · exact e
      · exact (rout ((show x = r from e) ▸ h.1)).elim
    · rintro rfl
      exact ⟨interior_subset qin, qw⟩
  let A := C ∩ W
  let B := C ∩ closure Wᶜ
  have ca : IsClosed A := c.inter wc
  have cb : IsClosed B := c.inter isClosed_closure
  have both : A ∪ B = C := by
    refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) ?_
    intro x h
    by_cases m : x ∈ W
    · exact Or.inl ⟨h,m⟩
    · exact Or.inr ⟨h,subset_closure m⟩
  have meet : A ∩ B = {q} := by
    rw [← unique, frontier_eq_closure_inter_closure, wc.closure_eq]
    ext x
    simp only [A, B, mem_inter_iff]
    tauto
  have one : frontier C ∩ W = {p} := by
    ext x
    exact ⟨fun h => by_contra fun n => (sub h.2).2.1 ⟨h.1,n⟩,
      fun h => (show x = p from h).symm ▸ (show p ∈ frontier C ∩ W from ⟨port,mem_of_mem_nhds w⟩)⟩
  have other : frontier C ∩ closure Wᶜ = frontier C \ {p} := by
    rw [closure_compl]
    ext x
    exact ⟨fun h => ⟨h.1, fun k => h.2 ((show x = p from k).symm ▸
      mem_interior_iff_mem_nhds.mpr w)⟩, fun h => ⟨h.1, fun k => h.2
        (one ▸ (show x ∈ frontier C ∩ W from ⟨h.1,interior_subset k⟩))⟩⟩
  have bw : frontier (closure Wᶜ) = frontier W := by
    rw [closure_compl, frontier_compl, frontier, reg, interior_interior, wc.frontier_eq]
  refine ⟨q, pts qw, qne, qin, A, B, ca, cb,
    keep_connected ca cb (both.symm ▸ cc) meet,
    keep_connected cb ca (by rw [union_comm,both]; exact cc)
      (by rw [inter_comm,meet]), fun _ h => (sub h.2).2.2, both, meet, ?_, ?_⟩
  · unfold A
    rw [closed_rim c wc, one, unique, singleton_union]
  · unfold B
    rw [closed_rim c isClosed_closure, other, bw, unique]

end PortCurve
