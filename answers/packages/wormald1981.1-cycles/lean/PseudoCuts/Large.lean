module

public import PseudoCuts.Polynomial

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

theorem shapes_total {t : ℕ} (hp : H ∈ shapes A t) : total (degree H) = 2 * t := by
  induction t generalizing H with
  | zero =>
    simp [shapes] at hp
    simp [hp, total, degree]
  | succ t ih =>
    rw [shapes] at hp
    obtain ⟨⟨x,y⟩, _, hm⟩ := mem_biUnion.mp hp
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hm
    rw [total_add, ih hP, show total (degree (edge x y)) = 2 from sum_degree_edge x y]
    omega

def thin (d : V → ℕ) (U : Finset V) (t : ℕ) : Finset (Graph V) :=
  (graphs d).filter fun G ↦ crossing G U = t

theorem thin_bound {B T t : ℕ} (hb : Bound R B) (hd : ∀ i, 3 ≤ d i ∧ d i ≤ R)
    (hn : 0 < Fintype.card V)
    (hU : cutoff B T ≤ #U) (hs : 2 * #U ≤ Fintype.card V) (ht : t ≤ T) :
    (Fintype.card V).choose #U * (Fintype.card V) ^ 2 * #(thin d U t) ≤
      loss R B T * #(graphs d) := by
  let n := Fintype.card V
  let I := shapes (univ : Finset V) t
  have hI : #I ≤ n ^ (2 * T) := by
    have e := shapes_card (univ : Finset V) t
    rw [card_univ, ← pow_mul] at e
    exact e.trans (Nat.pow_le_pow_right hn (by omega))
  have cover : thin d U t ⊆ I.biUnion (fixed d U) := by
    intro G hg
    obtain ⟨h, h'⟩ := mem_filter.mp hg
    have hv := (mem_graphs.mp h).1
    exact mem_biUnion.mpr ⟨bridge G U, shape_exact (bridge_valid hv U)
      ((bridge_total hv U).trans (congrArg (2 * ·) h')), mem_filter.mpr ⟨h, rfl⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn (n := 2 * T))
  rw [← mul_assoc, ← mul_assoc, mul_comm _ (Nat.choose _ _), mul_assoc _ _ (_ ^ 2), ← pow_add]
  refine (Nat.mul_le_mul_left _ (card_le_card cover)).trans ?_
  refine (scaled_union I (fixed d U) (c := loss R B T * #(graphs d)) ?_).trans
    (Nat.mul_le_mul_right _ hI)
  exact fun _ hp ↦ fixed_small hb hd hn hU hs ((shapes_total hp).le.trans (by omega))

def narrow (d : V → ℕ) (J T : ℕ) : Finset (Graph V) :=
  (range (Fintype.card V)).biUnion fun s ↦
    if J ≤ s ∧ 2 * s ≤ Fintype.card V then
      (range (T + 1)).biUnion fun t ↦ (univ.powersetCard s).biUnion fun U ↦ thin d U t
    else ∅

theorem mem_narrow {J T : ℕ} (h : G ∈ graphs d) (hn : 0 < Fintype.card V)
    (hs : J ≤ #U) (hh : 2 * #U ≤ Fintype.card V) (ht : crossing G U ≤ T) :
    G ∈ narrow d J T := by
  refine mem_biUnion.mpr ⟨#U, mem_range.mpr (by omega), ?_⟩
  rw [ite_eq_left ⟨hs, hh⟩]
  exact mem_biUnion.mpr ⟨crossing G U, mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨U, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_filter.mpr ⟨h,rfl⟩⟩⟩

/-- A cut with boundedly many crossing edges has a bounded side, up to
an exceptional fraction of order inverse size. See `lem:large`. -/
theorem few_narrow (R T : ℕ) :
    ∃ J C : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ), (∀ i, 3 ≤ d i ∧ d i ≤ R) →
      0 < Fintype.card V → Fintype.card V * #(narrow d J T) ≤ C * #(graphs d) := by
  obtain ⟨B, hb⟩ := envelope R
  refine ⟨cutoff B T, (T + 1) * loss R B T, ?_⟩
  intro V _ d hd hn
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq, mul_assoc (T + 1)]
  unfold narrow
  apply le_trans _ (le_of_eq (congrArg (· * ((T + 1) * (loss R B T * #(graphs d))))
    (card_range (Fintype.card V))))
  apply scaled_union
  intro s _
  split
  · rename_i p
    apply le_trans _ (le_of_eq (congrArg (· * (loss R B T * #(graphs d))) (card_range (T + 1))))
    apply scaled_union
    intro t ht
    rw [mem_range] at ht
    refine sized_union s (fun U ↦ thin d U t) fun U hu ↦ ?_
    rw [← hu] at p ⊢
    exact thin_bound hb hd hn p.1 p.2 (by omega)
  · simp

end PseudoCuts
