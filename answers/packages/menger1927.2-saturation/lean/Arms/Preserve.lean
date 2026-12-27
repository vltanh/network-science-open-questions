module

public import Arms.Cuts

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [TopologicalSpace X] {p : X} {n : ℕ} {E J L R : Set X} {T : Finset X}

omit [TopologicalSpace X] in
theorem missed (F : Fin n → Set X) (d : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (small : T.card < n) : ∃ i, Disjoint (F i) (T : Set X) := by
  by_contra! no
  have meets : ∀ i, ∃ x : T, x.val ∈ F i := by
    intro i
    obtain ⟨x, a, b⟩ := not_disjoint_iff.mp (no i)
    exact ⟨⟨x, b⟩, a⟩
  choose x hx using meets
  have inj : Injective x := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (d i j ne) (hx i) (eq.symm ▸ hx j)
  exact small.not_ge (by simpa using Fintype.card_le_of_injective _ inj)

theorem restrict_split (cut : Split p univ T L R) (cl : IsClosed E) (base : p ∈ E) :
    Split p E (T.filter (· ∈ E)) (E ∩ L) (E ∩ R) := by
  refine ⟨cl.inter cut.left, cl.inter cut.right, ?_, ?_, ⟨base, cut.base⟩,
    fun x => cut.away x.2⟩
  · rw [← inter_union_distrib_left, cut.cover, inter_univ]
  · ext x
    rw [Finset.coe_filter]
    simp only [mem_inter_iff, mem_ofPred, ← show x ∈ L ∩ R ↔ x ∈ T from Set.ext_iff.mp cut.overlap x]
    tauto

theorem glue (cut : Split p univ T L R) (cl : IsClosed J) (cov : E ∪ J = univ)
    {S : Finset X} {A B : Set X} (b : Split p E S A B)
    (left : E ∩ J ∩ A = E ∩ J ∩ (E ∩ L))
    (right : E ∩ J ∩ B = E ∩ J ∩ (E ∩ R)) :
    Split p univ (S ∪ T.filter (· ∉ E)) (A ∪ (J ∩ L)) (B ∪ (J ∩ R)) := by
  refine ⟨b.left.union (cl.inter cut.left), b.right.union (cl.inter cut.right),
    ?_, ?_, Or.inl b.base, fun x => x.elim b.away (fun z => cut.away z.2)⟩
  · rw [union_union_union_comm, b.cover, ← inter_union_distrib_left, cut.cover, inter_univ, cov]
  · ext x
    have u : x ∈ E ∨ x ∈ J := by
      change x ∈ E ∪ J
      rw [cov]
      exact mem_univ _
    have t := Set.ext_iff.mp b.cover x
    have v := Set.ext_iff.mp left x
    have w := Set.ext_iff.mp right x
    rw [Finset.coe_union, Finset.coe_filter, ← b.overlap]
    simp only [mem_ofPred, mem_inter_iff, mem_union, ← show x ∈ L ∩ R ↔ x ∈ T from Set.ext_iff.mp cut.overlap x] at t v w ⊢
    by_cases ex : x ∈ E
    · by_cases jx : x ∈ J
      · simp only [ex, jx, true_and] at v w
        simp [ex, jx, v, w]
      · simp [jx, ex]
    · have jx := u.resolve_left ex
      have ax : x ∉ A := fun a => ex (t.mp (Or.inl a))
      have bx : x ∉ B := fun a => ex (t.mp (Or.inr a))
      simp [ex, jx, ax, bx]

/-- Protected cuts and disjoint linkages prevent small separators of the root from the labels. See `lem:preserve`. -/
theorem preserve {X : Type} [TopologicalSpace X] {p : X}
    {n : ℕ} {E J : Fin n → Set X} {D : Set X} {a : Fin n → X}
    (cov : ∀ i, IsClosed (E i) ∧ IsClosed (J i) ∧ E i ∪ J i = univ ∧ p ∉ J i)
    (sep : ∀ i j, i ≠ j → Disjoint (E i ∩ J i) (E j ∩ J j))
    (res : ∀ i, Reserved p n (E i) (E i ∩ J i) D)
    (out : ∀ i j, a i ∈ J j)
    (C : Fin n → Set X) (link : ∀ i, IsPreconnected (C i) ∧ a i ∈ C i ∧ (C i ∩ D).Nonempty)
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (T : Finset X) (small : T.card < n) (L R : Set X) (cut : Split p univ T L R) :
    ∃ i, a i ∉ R := by
  by_contra! no
  obtain ⟨j, skip⟩ := missed (fun i => E i ∩ J i) sep small
  obtain ⟨ce, cj, eq, miss⟩ := cov j
  have pc : p ∈ E j := (show p ∈ E j ∪ J j by rw [eq]; exact mem_univ _).resolve_right miss
  have c := restrict_split cut ce pc
  obtain ⟨S, A, B, k, b, r, s, t, _⟩ := res j _
    (lt_of_le_of_lt (Finset.card_filter_le _ _) small)
    (skip.mono_right (Finset.coe_subset.mpr (Finset.filter_subset _ _))) _ _ c
  have v := glue cut cj eq b r s
  have sm : (S ∪ T.filter (· ∉ E j)).card < n :=
    lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add_right k _).trans_eq (Finset.card_filter_add_card_filter_not _))) small
  obtain ⟨i, free⟩ := missed C dis sm
  obtain ⟨pre, aC, z, zC, zd⟩ := link i
  obtain ⟨y, yc, u⟩ := isPreconnected_closed_iff.mp pre _ _ v.left v.right
    (by rw [v.cover]; exact subset_univ _) ⟨z, zC, Or.inl (t zd)⟩
    ⟨a i, aC, Or.inr ⟨out i j, no i⟩⟩
  exact disjoint_left.mp free yc (v.overlap ▸ u)

end Arms
