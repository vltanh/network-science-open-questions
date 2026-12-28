module

public import PortCurve.Pair

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


variable {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace A]

theorem fiber_closed (D : Diagram A) (q : A → Y) (qm : IsQuotientMap q)
    (rel : ∀ x y, q x = q y ↔ Related D.touch x y) : IsClosedMap q := by
  intro s c
  apply ((isQuotientMap_iff_isClosed.mp qm).2 _).mpr
  have eq : q ⁻¹' (q '' s) =
      Prod.fst '' ({p : A × A | Related D.touch p.1 p.2} ∩ (Prod.snd ⁻¹' s)) := by
    ext x
    constructor
    · rintro ⟨a, h, e⟩
      exact ⟨(x,a), ⟨(rel x a).mp e.symm, h⟩, rfl⟩
    · rintro ⟨⟨a,b⟩, ⟨e, h⟩, eq⟩
      change a = x at eq
      subst a
      exact ⟨b, h, ((rel x b).mpr e).symm⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ((relation_closed D).inter (c.preimage continuous_snd))

theorem fiber_t2 [T2Space A] (q : A → Y) (qm : IsQuotientMap q)
    (qc : IsClosedMap q) : T2Space Y := by
  have closed : ∀ y, IsClosed (q ⁻¹' ({y} : Set Y)) := by
    intro y
    obtain ⟨a, rfl⟩ := qm.surjective y
    have one : IsClosed ({q a} : Set Y) := by
      rw [← image_singleton]
      exact qc _ isClosed_singleton
    exact one.preimage qm.continuous
  have lift : ∀ y U, q ⁻¹' ({y} : Set Y) ⊆ U → y ∈ (q '' Uᶜ)ᶜ := by
    rintro y U a ⟨z, n, e⟩
    exact n (a e)
  refine (t2Space_iff Y).mpr fun x y ne => ?_
  obtain ⟨U, V, u, v, a, b, d⟩ := normal_separation (closed x) (closed y)
    (disjoint_left.mpr fun _ p t => ne ((show _ = x from p).symm.trans t))
  refine ⟨_, _, (qc _ u.isClosed_compl).isOpen_compl, (qc _ v.isClosed_compl).isOpen_compl,
    lift x U a, lift y V b, disjoint_left.mpr ?_⟩
  intro z zu zv
  obtain ⟨w, rfl⟩ := qm.surjective z
  exact disjoint_left.mp d (show w ∈ U from by_contra fun n => zu ⟨w, n, rfl⟩)
    (show w ∈ V from by_contra fun n => zv ⟨w, n, rfl⟩)

theorem level_respects (D : Diagram A) {s : Set A} (h : IsClopen s) :
    ∃ n, ∀ x ∈ s, D.cell n x ⊆ s := by
  choose k ok using fun x : s => D.basis x.val s (h.isOpen.mem_nhds x.property)
  obtain ⟨t, cover⟩ := h.isClosed.isCompact.elim_finite_subcover
    (fun x : s => D.cell (k x) x.val) (fun x => (D.clopen _ _).isOpen)
    (fun x m => mem_iUnion.mpr ⟨⟨x,m⟩, D.center _ x⟩)
  refine ⟨t.sup k, ?_⟩
  intro x m
  obtain ⟨a, at', ax⟩ := mem_iUnion₂.mp (cover m)
  refine (D.less x (Finset.le_sup (f := k) at')).trans ?_
  rw [D.part _ _ _ ax]
  exact ok a

theorem quotient_connected [Nonempty A] (D : Diagram A) (q : A → Y) (qm : IsQuotientMap q)
    (rel : ∀ x y, q x = q y ↔ Related D.touch x y) : ConnectedSpace Y := by
  have main : PreconnectedSpace Y := by
    apply preconnectedSpace_iff_clopen.mpr
    intro s h
    rcases s.eq_empty_or_nonempty with t | t
    · exact Or.inl t
    obtain ⟨n, u⟩ := level_respects D (h.preimage qm.continuous)
    obtain ⟨p, m⟩ := t
    obtain ⟨x, rfl⟩ := qm.surjective p
    have all : q ⁻¹' s = univ := by
      refine D.connect n _ ⟨x, m⟩ ?_
      intro a ha b l
      obtain ⟨d, da, e, eb, same⟩ := D.lift n a b l
      have good : q e ∈ s := (rel _ _ |>.mpr same) ▸ (show q d ∈ s from u a ha da)
      exact u e good ((D.part n b e eb).symm ▸ D.center n b)
    exact Or.inr (preimage_injective.mpr qm.surjective (all.trans (preimage_univ).symm))
  exact { toPreconnectedSpace := main, toNonempty := ⟨q (Classical.arbitrary A)⟩ }

end PortCurve
