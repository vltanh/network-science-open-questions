module

public import Arms.Preserve

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [TopologicalSpace X] {p : X} {V : ℕ → Set X}

/-- A connected crossing of three consecutive links with a chosen interface point. -/
structure Gate (V : ℕ → Set X) (j : ℕ) where
  G : Set X
  x : X
  con : IsConnected G
  first : V (3*j) ⊆ G
  last : V (3*j+2) ⊆ G
  point : x ∈ G
  touch : x ∈ closure (V (3*j))
  mid : x ∈ V (3*j+1) ∪ V (3*j+2)
  narrow : ∀ z ∈ G, z ∈ V (3*j) ∨ z = x ∨
    (z ∈ V (3*j+1) ∪ V (3*j+2) ∧ z ∉ closure (V (3*j)))

theorem gates [LocallyConnectedSpace X] (h : Chain p V) (j : ℕ) : Nonempty (Gate V j) := by
  let R := V (3*j)
  let M := V (3*j+1)
  let T := V (3*j+2)
  have om : IsOpen (M ∪ T) := (h.1 _).1.union (h.1 _).1
  have mt : IsConnected (M ∪ T) :=
    (h.1 (3*j+1)).2.1.union (h.2.1 (3*j+1)) (h.1 _).2.1
  obtain ⟨t, tt⟩ := (h.1 (3*j+2)).2.1.1
  let S := connectedComponentIn ((M ∪ T) \ closure R) t
  have st : T ⊆ S := by
    refine (h.1 (3*j+2)).2.1.2.subset_connectedComponentIn tt ?_
    exact fun z m => ⟨Or.inr m, fun v => disjoint_left.mp
      (h.2.2.1 (3*j) (3*j+2) (by omega)) v (subset_closure m)⟩
  have cs : IsConnected S := ⟨⟨t, st tt⟩, isPreconnected_connectedComponentIn⟩
  have os : IsOpen S := (om.sdiff isClosed_closure).connectedComponentIn
  have sub : S ⊆ (M ∪ T) \ closure R := connectedComponentIn_subset _ _
  have meet : ∃ x ∈ M ∪ T, x ∈ closure S ∧ x ∈ closure R := by
    by_contra! no
    have cov : M ∪ T ⊆ S ∪ (closure S)ᶜ := by
      intro z m
      by_cases e : z ∈ closure S
      · have pre := cs.2.subset_closure (subset_insert _ _) (insert_subset e subset_closure)
        have q := pre.subset_connectedComponentIn (mem_insert_of_mem _ (st tt))
          (insert_subset (show z ∈ (M ∪ T) \ closure R from ⟨m, no z m e⟩) sub)
        exact Or.inl (q (mem_insert _ _))
      · exact Or.inr e
    have all := mt.2.subset_left_of_subset_union os isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun _ a b => b (subset_closure a)) cov ⟨t, Or.inr tt, st tt⟩
    obtain ⟨z, r, m⟩ := h.2.1 (3*j)
    exact (sub (all (Or.inl m))).2 (subset_closure r)
  obtain ⟨x, m, xs, xr⟩ := meet
  have joined : IsConnected (R ∪ insert x S) := by
    have a : IsConnected (insert x R) := (h.1 (3*j)).2.1.subset_closure
      (subset_insert _ _) (insert_subset xr subset_closure)
    have b := cs.subset_closure (subset_insert _ _) (insert_subset xs subset_closure)
    have eq : insert x R ∪ insert x S = R ∪ insert x S := by ext; simp; tauto
    rw [← eq]
    exact a.union ⟨x, mem_insert _ _, mem_insert _ _⟩ b
  refine ⟨R ∪ insert x S, x, joined, subset_union_left, fun z m => Or.inr (Or.inr (st m)),
    Or.inr (Or.inl rfl), xr, m, ?_⟩
  rintro z (r | w | s)
  · exact Or.inl r
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (sub s))

theorem Gate.index {j : ℕ} (a : Gate V j) {z : X} (m : z ∈ a.G) :
    ∃ k, 3*j ≤ k ∧ k ≤ 3*j+2 ∧ z ∈ V k := by
  have u : z ∈ V (3*j) ∨ z ∈ V (3*j+1) ∪ V (3*j+2) := by
    rcases a.narrow z m with v | rfl | v
    · exact Or.inl v
    · exact Or.inr a.mid
    · exact Or.inr v.1
  rcases u with r | w | s
  · exact ⟨_, le_rfl, by omega, r⟩
  · exact ⟨3*j+1, by omega, by omega, w⟩
  · exact ⟨3*j+2, by omega, by omega, s⟩

end Arms
