module

public import PortCurve.Defs

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


variable {X : Type} [MetricSpace X]

def Narrow (p : X) (s : Set X) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ W ∈ 𝓝 p, IsClosed W ∧ W ⊆ U ∧ (frontier W ∩ s).Subsingleton

theorem alternative (p : X) (s : Set X) (h : Bound p 3) : Narrow p s ∨ Narrow p sᶜ := by
  by_cases a : Narrow p s
  · exact Or.inl a
  right
  unfold Narrow at a
  push Not at a
  obtain ⟨B, bp, bad⟩ := a
  intro U up
  obtain ⟨K, kp, kc, ku⟩ := exists_mem_nhds_isClosed_subset (Filter.inter_mem up bp)
  obtain ⟨V, vp, vk, vf⟩ := h K kp
  have ck := kc.closure_subset_iff.mpr vk
  refine ⟨closure V, Filter.mem_of_superset vp subset_closure, isClosed_closure,
    ck.trans (ku.trans inter_subset_left), ?_⟩
  have n := bad (closure V) (Filter.mem_of_superset vp subset_closure) isClosed_closure
    (ck.trans (ku.trans inter_subset_right))
  have b : (frontier (closure V)).encard ≤ 3 := by
    simpa using (encard_mono frontier_closure_subset).trans vf
  generalize frontier (closure V) = F at *
  by_contra ne
  have two : ∀ A : Set X, ¬ A.Subsingleton → 2 ≤ A.encard := by
    intro A t
    have lt := lt_of_not_ge (mt encard_le_one_iff_subsingleton.mp t)
    exact le_of_not_gt fun l => lt.not_ge ((ENat.lt_add_one_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mp l)
  have d : Disjoint (F ∩ s) (F ∩ sᶜ) := disjoint_left.mpr fun _ a b => b.2 a.2
  have tot := add_le_add (two _ n.not_subsingleton) (two _ ne)
  rw [← encard_union_eq d, inter_union_compl] at tot
  exact (by decide : ¬ (2:ℕ∞) + 2 ≤ 3) (tot.trans b)

theorem replace_side {p : X} {s O U : Set X} (h : Narrow p s)
    (sep : frontier s ∩ O ⊆ {p}) (u : U ∈ 𝓝 p) (small : U ⊆ O) :
    ∃ I t : Set X, IsClosed I ∧ I ⊆ U ∧ (frontier I).encard ≤ 2 ∧ Agree s t I ∧
      (frontier t ∩ O).Subsingleton ∧ frontier t ∩ O ⊆ interior I := by
  obtain ⟨W, wp, wc, wu, one⟩ := h U u
  obtain ⟨V, vp, vc, vw, unique⟩ := h (interior W) (interior_mem_nhds.mpr wp)
  have within := wu.trans small
  have inside : ∀ x ∈ closure s ∩ O, x ≠ p → x ∈ interior s := by
    intro x a ne
    by_contra n
    exact ne (sep ⟨⟨a.1, n⟩, a.2⟩)
  have block : frontier (W ∩ closure s) ⊆ (frontier W ∩ s) ∪ {p} := by
    intro x hx
    have xw := ((wc.inter isClosed_closure).frontier_subset hx).1
    by_cases e : x = p
    · exact Or.inr e
    have xi := inside x ⟨((wc.inter isClosed_closure).frontier_subset hx).2, within xw⟩ e
    refine Or.inl ⟨⟨subset_closure xw, fun t => hx.2 ?_⟩, interior_subset xi⟩
    rw [interior_inter]
    exact ⟨t, interior_mono subset_closure xi⟩
  have reduced : frontier (s ∩ Vᶜ) ∩ O ⊆ frontier V ∩ interior s := by
    rintro x ⟨a, b⟩
    have out : x ∉ interior V := by
      have z := (closure_mono inter_subset_right a.1)
      rwa [closure_compl] at z
    have ne : x ≠ p := fun e => out (e.symm ▸ mem_interior_iff_mem_nhds.mpr vp)
    have xi := inside x ⟨closure_mono inter_subset_left a.1, b⟩ ne
    have xv : x ∈ closure V := by
      by_contra nt
      apply a.2
      rw [interior_inter, interior_compl]
      exact ⟨xi, nt⟩
    exact ⟨⟨xv, out⟩, xi⟩
  refine ⟨W ∩ closure s, s ∩ Vᶜ, wc.inter isClosed_closure, inter_subset_left.trans wu,
    ?_, ?_, unique.anti (reduced.trans (inter_subset_inter_right _ interior_subset)), ?_⟩
  · refine (encard_mono block).trans ((encard_union_le _ _).trans ?_)
    rw [encard_singleton]
    exact (add_le_add_left (encard_le_one_iff_subsingleton.mpr one) 1).trans (by decide)
  · intro x hx
    exact ⟨fun m => ⟨m, fun v => hx ⟨interior_subset (vw v), subset_closure m⟩⟩, And.left⟩
  · intro x a
    rw [interior_inter]
    exact ⟨vw (vc.frontier_subset (reduced a).1), interior_mono subset_closure (reduced a).2⟩

/-- One replacement leaves at most one exit inside a closed region with at most two exits. See `lem:change`. -/
theorem change {X : Type} [MetricSpace X] (p : X) (s O U : Set X) (h : Bound p 3)
    (sep : frontier s ∩ O ⊆ {p}) (u : U ∈ 𝓝 p) (small : U ⊆ O) :
    ∃ I t : Set X, IsClosed I ∧ I ⊆ U ∧ (frontier I).encard ≤ 2 ∧ Agree s t I ∧
      (frontier t ∩ O).Subsingleton ∧ frontier t ∩ O ⊆ interior I := by
  rcases alternative p s h with a | a
  · exact replace_side a sep u small
  have sc : frontier sᶜ ∩ O ⊆ {p} := by simpa using sep
  obtain ⟨I, t, c, i, b, e, sub, loc⟩ := replace_side a sc u small
  exact ⟨I, tᶜ, c, i, b, fun x hx => by simpa using not_congr (e x hx),
    by simpa using sub, by simpa using loc⟩

end PortCurve
