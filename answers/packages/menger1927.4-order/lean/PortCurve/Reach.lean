module

public import PortCurve.Tidy

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


/-- An approaching piece of finite frontier meets every sufficiently small frontier about the missing point. See `lem:reach`. -/
theorem reaches {X : Type} [MetricSpace X] [ConnectedSpace X] (p : X) (A : Set X)
    (thin : (frontier A).Finite) (inCl : p ∈ closure A) (away : p ∉ A) :
    ∃ U ∈ 𝓝 p, ∀ W ∈ 𝓝 p, W ⊆ U → (frontier W ∩ A).Nonempty := by
  by_contra! bad
  let N := (frontier A \ {p})ᶜ
  have nh : N ∈ 𝓝 p :=
    (show IsClosed (frontier A \ {p}) from thin.sdiff.isClosed).isOpen_compl.mem_nhds
      (fun e => e.2 rfl)
  obtain ⟨K, kp, kc, kn⟩ := exists_mem_nhds_isClosed_subset nh
  obtain ⟨V, vp, vk, vf⟩ := bad K kp
  obtain ⟨x, xv, xa⟩ := mem_closure_iff_nhds.mp inCl V vp
  have ne : p ≠ x := fun e => away (e.symm ▸ xa)
  obtain ⟨W, wp, wx, wf⟩ := bad {x}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds ne)
  have h : A ∩ (V ∩ Wᶜ) ≠ univ := fun e =>
    away (show p ∈ A ∩ (V ∩ Wᶜ) from e.symm ▸ mem_univ p).1
  obtain ⟨y, hy⟩ := nonempty_frontier_iff.mpr
    (show (A ∩ (V ∩ Wᶜ)).Nonempty ∧ _ from ⟨⟨x, xa, xv, fun m => wx m rfl⟩, h⟩)
  have m := closure_inter_subset_inter_closure _ _ hy.1
  have pair := closure_inter_subset_inter_closure _ _ m.2
  have yn := kn ((kc.closure_subset_iff.mpr vk) pair.1)
  have ynp : y ≠ p := by
    intro e
    have out := pair.2
    rw [closure_compl] at out
    exact out (e.symm ▸ mem_interior_iff_mem_nhds.mpr wp)
  have yi : y ∈ interior A := by
    by_contra n
    exact yn ⟨⟨m.1,n⟩,ynp⟩
  have vi : y ∈ interior V := by
    by_contra n
    exact not_nonempty_iff_eq_empty.mpr vf ⟨y, ⟨pair.1,n⟩, interior_subset yi⟩
  have wi : y ∈ interior Wᶜ := by
    by_contra n
    have a : y ∈ frontier Wᶜ := ⟨pair.2,n⟩
    rw [frontier_compl] at a
    exact not_nonempty_iff_eq_empty.mpr wf ⟨y, a, interior_subset yi⟩
  exact hy.2 (by rw [interior_inter, interior_inter]; exact ⟨yi,vi,wi⟩)

theorem pair_bound {X : Type} {A : Set X} {x y : X} (bd : A.encard ≤ 2)
    (u : x ∈ A) (v : y ∈ A) (ne : x ≠ y) : A ⊆ {x,y} := by
  intro z a
  by_contra n
  have sub : insert z ({x,y} : Set X) ⊆ A := by
    intro w b
    rcases b with e | e | e
    · exact (show w = z from e).symm ▸ a
    · exact (show w = x from e).symm ▸ u
    · exact (show w = y from e).symm ▸ v
  have t := (encard_mono sub).trans bd
  rw [encard_insert_of_notMem n, encard_pair ne] at t
  exact (by decide : ¬ (2:ℕ∞) + 1 ≤ 2) t

/-- Three disjoint approaching sets of finite frontier force order greater than two. See `lem:directions`. -/
theorem directions {X : Type} [MetricSpace X] [ConnectedSpace X] (p : X)
    (A B C : Set X) (fa : (frontier A).Finite) (fb : (frontier B).Finite)
    (fc : (frontier C).Finite) (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) (cl : p ∈ closure A ∩ closure B ∩ closure C)
    (out : p ∉ A ∪ B ∪ C) : ¬ Bound p 2 := by
  intro h
  obtain ⟨U, u, a⟩ := reaches p A fa cl.1.1 (fun m => out (Or.inl (Or.inl m)))
  obtain ⟨V, v, d⟩ := reaches p B fb cl.1.2 (fun m => out (Or.inl (Or.inr m)))
  obtain ⟨Q, j, e⟩ := reaches p C fc cl.2 (fun m => out (Or.inr m))
  obtain ⟨W, w, i, k⟩ := h _ (Filter.inter_mem u (Filter.inter_mem v j))
  obtain ⟨x, xw, xa⟩ := a W w (i.trans inter_subset_left)
  obtain ⟨y, yw, yb⟩ := d W w ((i.trans inter_subset_right).trans inter_subset_left)
  obtain ⟨z, zw, zc⟩ := e W w ((i.trans inter_subset_right).trans inter_subset_right)
  have ne : x ≠ y := fun eq => disjoint_left.mp ab (eq ▸ xa) yb
  rcases pair_bound (by simpa using k) xw yw ne zw with eq | eq
  · exact disjoint_left.mp ac xa ((show z = x from eq) ▸ zc)
  · exact disjoint_left.mp bc yb ((show z = y from eq) ▸ zc)

end PortCurve
