module

public import FixedEdges.Fibers

/-! Component counts, sizes and surplus from the unordered profile. -/

public noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {I : Type} {k e : I → ℕ} {n : ℕ} {G : SimpleGraph (Fin n)}

abbrev Labels (k e : I → ℕ) (G : SimpleGraph (Fin n)) :=
  Preserves (fun i => (k i, e i)) (entry G)

/-- The number of components is the length of the list. -/
theorem count_of_profile (h : profile k e G) :
    Nat.card G.ConnectedComponent = Nat.card I := by
  obtain ⟨p, _⟩ := h
  exact Nat.card_congr p.symm

/-- A threshold for the largest connected component may be tested entry by entry. -/
theorem largest_of_profile (h : profile k e G) (b : ℕ) :
    bounded b G ↔ ∀ i, k i ≤ b := by
  obtain ⟨p, hp⟩ := h
  change (∀ c, (entry G c).1 ≤ b) ↔ _
  rw [← p.forall_congr_right]
  simp only [hp]

variable [Fintype I]

/-- The entries partition both the vertices and the edges. -/
theorem totals (h : profile k e G) :
    (∑ i, k i) = n ∧ (∑ i, e i) = G.edgeSet.ncard := by
  obtain ⟨p, hp⟩ := h
  let := Fintype.ofFinite G.ConnectedComponent
  constructor
  · have hs := p.sum_comp (fun c => (entry G c).1)
    simp only [hp] at hs
    rw [hs]
    change (∑ c : G.ConnectedComponent, c.supp.ncard) = n
    rw [G.sum_connectedComponent_ncard_supp, Nat.card_fin]
  · have hs := p.sum_comp (fun c => (entry G c).2)
    simp only [hp] at hs
    rw [hs]
    exact G.sum_connectedComponent_ncard_edgeSet

/-- Each component contributes its number of edges beyond a spanning tree. -/
theorem surplus (h : profile k e G) :
    G.edgeSet.ncard + Nat.card G.ConnectedComponent =
      n + ∑ i, (e i + 1 - k i) := by
  obtain ⟨hv, he⟩ := totals h
  have hc := count_of_profile h
  obtain ⟨p, hp⟩ := h
  have hm (i : I) : k i ≤ e i + 1 := by
    have hi := (p i).connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq, ← (p i).ncard_supp] at hi
    have h := hp i
    simp only [entry, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact hi
  have hs := sum_congr (rfl : (univ : Finset I) = _) (fun i _ => Nat.add_sub_of_le (hm i))
  rw [sum_add_distrib, sum_add_distrib, hv, he, sum_const, card_univ, smul_eq_mul, mul_one] at hs
  rw [hc, Nat.card_eq_fintype_card, hs]

lemma labels_count (h : profile k e G) :
    Nat.card (Labels k e G) = repeats k e := by
  obtain ⟨p, hp⟩ := h
  rw [← repeat_count]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl I) p.symm)
  intro σ
  apply forall_congr'
  intro i
  change entry G (σ i) = _ ↔ (k (p.symm (σ i)), e (p.symm (σ i))) = _
  rw [← hp, p.apply_symm_apply]

end FixedEdges
