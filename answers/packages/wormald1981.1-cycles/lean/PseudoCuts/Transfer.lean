module

public import PseudoCuts.Criteria
public import PseudoCuts.Large

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

theorem sparse_outside {m J : ℕ} (h : G ∈ graphs d) (hi : ∀ i, d i ≤ R)
    (hn : 0 < Fintype.card V) (small : G ∉ crowded d (J + m))
    (large : G ∉ narrow d J (m * R)) : SparseCuts G m := by
  intro U hs hb
  obtain ⟨v, e⟩ := mem_graphs.mp h
  have ht : crossing G U ≤ m * R := by
    refine (boundary_bounds v U).2.trans ?_
    rw [e]
    exact (sum_upper _ fun i _ ↦ hi i).trans (Nat.mul_le_mul_right _ hb)
  have hJ : #U < J := lt_of_not_ge fun hle ↦ large (mem_narrow h hn hle hs ht)
  have hm : #(U ∪ boundary G U) ≤ #U + #(boundary G U) := card_union_le _ _
  have he : internal G (U ∪ boundary G U) ≤ 2 * #(U ∪ boundary G U) := by
    by_contra! ha
    exact small (mem_biUnion.mpr ⟨#(U ∪ boundary G U), mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨_, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_filter.mpr ⟨h, ha⟩⟩⟩)
  have := union_internal v U
  rw [← add_volume]
  omega

/-- Simultaneous transfer to the distinct degree and cycle costs. See `thm:transfer`. -/
theorem transfer (R k : ℕ) :
    ∃ C N : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ), (∀ i, 3 ≤ d i ∧ d i ≤ R) →
      N ≤ Fintype.card V →
      Fintype.card V * #((graphs d).filter fun G ↦ ¬Predicts G k) ≤ C * #(graphs d) := by
  obtain ⟨J, c, hc⟩ := few_narrow R ((R + k) * R)
  obtain ⟨b, hb⟩ := few_crowded R (J + (R + k))
  refine ⟨b + c, J + (R + k) + 2 + (R + 1) * (2 * k), ?_⟩
  intro V _ d hd hn
  have hp : 0 < Fintype.card V := by omega
  have sub : ((graphs d).filter fun G ↦ ¬Predicts G k) ⊆
      crowded d (J + (R + k)) ∪ narrow d J ((R + k) * R) := by
    intro G hg
    obtain ⟨hm, bad⟩ := mem_filter.mp hg
    by_contra h
    rw [mem_union, not_or] at h
    obtain ⟨hv, e⟩ := mem_graphs.mp hm
    have hs := sparse_outside hm (fun i ↦ (hd i).2) hp h.1 h.2
    exact bad (predict hv (fun i ↦ by rw [e]; exact (hd i).1)
      (R := R) (fun i ↦ by rw [e]; exact (hd i).2) (by omega) hs)
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [mul_add, add_mul b c]
  exact Nat.add_le_add (hb d hd (by omega)) (hc d hd hp)

end PseudoCuts
