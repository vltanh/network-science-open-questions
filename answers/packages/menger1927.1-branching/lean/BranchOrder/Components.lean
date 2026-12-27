module

public import BranchOrder.Defs

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


/-- A finite cover by preconnected pieces counts components. See `lem:cover`. -/
theorem components {X : Type} [TopologicalSpace X] (s : Set X) (n : ℕ) :
    Few s n ↔ ∃ U : Fin n → Set X, (∀ i, IsPreconnected (U i)) ∧ s = ⋃ i, U i := by
  constructor
  · rintro ⟨e⟩
    let C (i : Fin n) := {x : s | e (ConnectedComponents.mk x) = i}
    have con (i : Fin n) : IsPreconnected (C i) := by
      rcases (C i).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · rw [h]; exact isPreconnected_empty
      have key : C i = connectedComponent x := by
        ext y
        change e (ConnectedComponents.mk y) = i ↔ _
        rw [← show e (ConnectedComponents.mk x) = i from hx, e.injective.eq_iff,
          ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
      rw [key]
      exact isPreconnected_connectedComponent
    refine ⟨fun i => Subtype.val '' C i,
      fun i => (con i).image _ continuous_subtypeVal.continuousOn, ?_⟩
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨e (ConnectedComponents.mk ⟨x, hx⟩), ⟨x, hx⟩, rfl, rfl⟩
    · intro h
      obtain ⟨_, z, _, rfl⟩ := mem_iUnion.mp h
      exact z.2
  · rintro ⟨U, con, cov⟩
    let sel := surjInv (ConnectedComponents.surjective_coe (α := s))
    have split : ∀ a : ConnectedComponents s, ConnectedComponents.mk (sel a) = a :=
      rightInverse_surjInv ConnectedComponents.surjective_coe
    have mem (a : ConnectedComponents s) : ∃ i, (sel a).val ∈ U i := by
      apply mem_iUnion.mp
      rw [← cov]
      exact (sel a).property
    choose f hf using mem
    refine ⟨⟨f, ?_⟩⟩
    intro a b e
    have sub : U (f a) ⊆ s := by rw [cov]; exact subset_iUnion _ _
    have hmem := (con _).subset_connectedComponentIn (hf a) sub
      (show (sel b).val ∈ U (f a) by rw [e]; exact hf b)
    rw [connectedComponentIn_eq_image (sel a).property] at hmem
    obtain ⟨z, hz, ez⟩ := hmem
    have eq : z = sel b := Subtype.ext ez
    subst z
    have step := ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq_iff_mem.mpr hz)
    exact (split a).symm.trans (step.symm.trans (split b))

/-- A local bound on the number of frontier points bounds branching order. See `lem:point`. -/
theorem point_bound {X : Type} [TopologicalSpace X] {p : X} {n : ℕ} (h : At p n)
    (m : ℕ) (small : ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ Nonempty (frontier U ↪ Fin m)) :
    n ≤ m := by
  apply h.2
  intro O hO
  obtain ⟨U, hU, sub, ⟨e⟩⟩ := small O hO
  have r := rightInverse_surjInv (ConnectedComponents.surjective_coe (α := frontier U))
  exact ⟨U, hU, sub, ⟨⟨_, e.injective.comp r.injective⟩⟩⟩

theorem one_component {X : Type} [TopologicalSpace X] {s : Set X} (h : IsPreconnected s) :
    Few s 1 := by
  exact (components s 1).mpr ⟨fun _ => s, fun _ => h, (iUnion_const s).symm⟩

theorem positive_order {X : Type} [TopologicalSpace X] [T1Space X] [ConnectedSpace X]
    [Nontrivial X] (p : X) (n : ℕ) (h : AtMost p n) : 1 ≤ n := by
  obtain ⟨q, ne⟩ := exists_ne p
  obtain ⟨U, hu, sub, hU⟩ := h {q}ᶜ (isOpen_compl_singleton.mem_nhds ne.symm)
  have hne : U ≠ univ := fun e => sub (e.symm ▸ mem_univ q) rfl
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨⟨p, mem_of_mem_nhds hu⟩, hne⟩
  obtain ⟨e⟩ := hU
  exact Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (e (ConnectedComponents.mk ⟨x, hx⟩)).isLt)

theorem open_to_bound {X : Type} [TopologicalSpace X] {p : X} {n : ℕ} (h : OpenWitness p n) :
    AtMost p n := by
  intro O ho
  obtain ⟨U, sub, op, mem, _, b⟩ := h O ho
  exact ⟨U, op.mem_nhds mem, sub, b⟩

end BranchOrder
