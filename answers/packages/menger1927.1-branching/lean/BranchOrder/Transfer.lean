module

public import BranchOrder.Priority

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


variable {X : Type} [TopologicalSpace X]

/-- Open sets subordinate to O, with frontier in the component and
closed trace in the specified part of that component. -/
def pieces (p : X) (O : Set X) (U : Set (connectedComponent p)) : Set (Set X) :=
  {V | IsOpen V ∧ V ⊆ O ∧ Subtype.val ⁻¹' closure V ⊆ U ∧ frontier V ⊆ connectedComponent p}

theorem pieces_cross {p : X} {O P : Set X} {U T : Set (connectedComponent p)}
    (dis : Disjoint U T) {V W : Set X} (v : V ∈ pieces p O U) (w : W ∈ pieces p P T) :
    V ∩ closure W ⊆ W := by
  rintro x ⟨xv, xw⟩
  by_contra out
  have bd : x ∈ frontier W := by rw [w.1.frontier_eq]; exact ⟨xw, out⟩
  let a : connectedComponent p := ⟨x, w.2.2.2 bd⟩
  exact disjoint_left.mp dis (v.2.2.1 (show a.val ∈ closure V from subset_closure xv))
    (w.2.2.1 xw)

theorem pieces_enum [SecondCountableTopology X] (p : X) (O : Set X)
    (U : Set (connectedComponent p)) : ∃ V : ℕ → Set X,
      (∀ i, V i ∈ pieces p O U) ∧ ⋃ i, V i = ⋃₀ pieces p O U := by
  apply enumerate_opens (pieces p O U) _ (fun _ v => v.1)
  simp [pieces]

variable [T2Space X] [CompactSpace X]

theorem pieces_cover (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n)
    (p : X) {O : Set X} (op : IsOpen O) {U : Set (connectedComponent p)} (ou : IsOpen U)
    (sub : U ⊆ Subtype.val ⁻¹' O) {x : connectedComponent p} (hx : x ∈ U) :
    x.val ∈ ⋃₀ pieces p O U := by
  obtain ⟨P, po, eq⟩ := IsInducing.subtypeVal.isOpen_iff.mp ou
  have xp : x.val ∈ P := (show x ∈ Subtype.val ⁻¹' P by rwa [eq])
  obtain ⟨V, vo, xv, inc, bd⟩ := thin h x.val
    ((op.inter po).mem_nhds (show x.val ∈ O ∩ P from ⟨sub hx, xp⟩))
  rw [← connectedComponent_eq x.2] at bd
  have s : Subtype.val ⁻¹' closure V ⊆ U := by
    rw [← eq]
    exact preimage_mono (inc.trans inter_subset_right)
  exact ⟨V, ⟨vo, subset_closure.trans (inc.trans inter_subset_left), s, bd⟩, xv⟩

theorem pieces_foreign (p : X) (U : Set (connectedComponent p)) {x : X}
    (out : x ∉ connectedComponent p) : x ∈ ⋃₀ pieces p univ U := by
  obtain ⟨C, cc, pc, xc⟩ := clopen_cut p out
  refine ⟨Cᶜ, ⟨cc.compl.isOpen, subset_univ _, ?_, ?_⟩, xc⟩
  · rw [cc.compl.isClosed.closure_eq]
    intro a ha
    exact (ha (cc.connectedComponent_subset pc a.2)).elim
  · rw [cc.compl.frontier_eq]
    exact empty_subset _

/-- Relatively open sets of components extend without any extra frontier. See `thm:extension`. -/
theorem extension {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n)
    (p : X) {O : Set X} (op : IsOpen O) (U : Set (connectedComponent p)) (ou : IsOpen U)
    (sub : U ⊆ Subtype.val ⁻¹' O) :
    ∃ V ⊆ O, IsOpen V ∧ Subtype.val ⁻¹' V = U ∧ frontier V = Subtype.val '' frontier U := by
  let T := (closure U)ᶜ
  have dis : Disjoint U T := disjoint_left.mpr (fun _ hu ht => ht (subset_closure hu))
  obtain ⟨V, v, cv⟩ := pieces_enum p O U
  obtain ⟨W, w, cw⟩ := pieces_enum p univ T
  have coverV {a : connectedComponent p} (ha : a ∈ U) : ∃ i, a.val ∈ V i := by
    rw [← mem_iUnion, cv]
    exact pieces_cover h p op ou sub ha
  have coverW {x : X} (hx : x ∉ Subtype.val '' closure U) : ∃ i, x ∈ W i := by
    rw [← mem_iUnion, cw]
    by_cases e : x ∈ connectedComponent p
    · have m : (⟨x, e⟩ : connectedComponent p) ∈ T := fun k => hx ⟨_, k, rfl⟩
      exact pieces_cover h p isOpen_univ isClosed_closure.isOpen_compl (fun _ _ => mem_univ _) m
    · exact pieces_foreign p T e
  have trace : Subtype.val ⁻¹' firstOpen V W = U := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi, _⟩ := mem_iUnion.mp ha
      exact (v i).2.2.1 (subset_closure hi)
    · intro ha
      obtain ⟨i, hi⟩ := coverV ha
      refine mem_iUnion.mpr ⟨i, hi, ?_⟩
      intro hw
      obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp hw
      exact disjoint_left.mp dis ha ((w j).2.2.1 hj)
  have vo (i : ℕ) := (v i).1
  have wo (i : ℕ) := (w i).1
  have bd {x : X} (hx : x ∈ frontier (firstOpen V W)) :
      ¬ ∃ i, x ∈ V i ∨ x ∈ W i :=
    priority vo wo (fun i j => pieces_cross dis (v i) (w j))
      (fun i j => pieces_cross dis.symm (w i) (v j)) hx
  refine ⟨firstOpen V W, ?_, open_first vo W, trace, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i, hi, _⟩ := mem_iUnion.mp hx
    exact (v i).2.1 hi
  · intro x hx
    have inc : x ∈ Subtype.val '' closure U := by
      by_contra out
      obtain ⟨i, hi⟩ := coverW out
      exact bd hx ⟨i, Or.inr hi⟩
    obtain ⟨a, ha, rfl⟩ := inc
    rw [ou.frontier_eq]
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    intro hU
    obtain ⟨i, hi⟩ := coverV hU
    exact bd hx ⟨i, Or.inl hi⟩
  · rw [image_subset_iff, ← trace]
    exact continuous_subtypeVal.frontier_preimage_subset _

/-- Ambient branching order is a lower bound on ordinary order in the component. See `thm:transfer`. -/
theorem transfer {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n)
    (p : X) (n : ℕ) (hp : At p n) (m : ℕ)
    (small : ∀ O ∈ 𝓝 (⟨p, mem_connectedComponent⟩ : connectedComponent p),
      ∃ U ⊆ O, IsOpen U ∧ (⟨p, mem_connectedComponent⟩ : connectedComponent p) ∈ U ∧
        Nonempty (frontier U ↪ Fin m)) :
    n ≤ m := by
  apply point_bound hp m
  intro O ho
  have po : (Subtype.val : connectedComponent p → X) ⁻¹' interior O ∈
      𝓝 (⟨p, mem_connectedComponent⟩ : connectedComponent p) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ho))
  obtain ⟨U, sub, ou, base, ⟨e⟩⟩ := small _ po
  obtain ⟨V, incl, vo, trace, fr⟩ := extension h p isOpen_interior U ou sub
  have inside : p ∈ V := by
    rw [← trace] at base
    exact base
  refine ⟨V, vo.mem_nhds inside, incl.trans interior_subset, ?_⟩
  rw [fr]
  exact ⟨(Equiv.Set.image _ _ Subtype.val_injective).symm.toEmbedding.trans e⟩

end BranchOrder
