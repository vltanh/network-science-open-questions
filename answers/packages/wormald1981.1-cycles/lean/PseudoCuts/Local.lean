module

public import PseudoCuts.Patterns
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

theorem sized_union {α : Type} [DecidableEq α] (s : ℕ) (t : Finset V → Finset α) {a c : ℕ}
    (h : ∀ U, #U = s → (Fintype.card V).choose s * a * #(t U) ≤ c) :
    a * #((univ.powersetCard s).biUnion t) ≤ c := by
  let I := (univ : Finset V).powersetCard s
  by_cases p : I = ∅
  · change a * #(I.biUnion t) ≤ c
    simp [p]
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (ne_empty_iff_nonempty.mp p))
  rw [← mul_assoc]
  apply scaled_union
  intro U hu
  simp only [I, card_powersetCard, card_univ]
  exact h U (mem_powersetCard.mp hu).2

def overfull (d : V → ℕ) (U : Finset V) : Finset (Graph V) :=
  (graphs d).filter fun G ↦ 2 * #U < internal G U

theorem overfull_bound (hd : ∀ i, 3 ≤ d i ∧ d i ≤ R) (U : Finset V)
    (hs : #U < Fintype.card V) :
    (Fintype.card V).choose #U * Fintype.card V * #(overfull d U) ≤
      (#U ^ 2 * (R ^ 3 + 2)) ^ (#U + 1) * #(graphs d) := by
  let t := fun H : Graph V ↦ (graphs d).filter fun G ↦ H ≤ G
  have cover : overfull d U ⊆ (shapes U (#U + 1)).biUnion t := by
    intro G hg
    obtain ⟨hm, he⟩ := mem_filter.mp hg
    obtain ⟨H, hp, hl⟩ := shape_excess (mem_graphs.mp hm).1 he
    exact mem_biUnion.mpr ⟨H, hp, mem_filter.mpr ⟨hm, hl⟩⟩
  have hn : Fintype.card V + 2 * (#U + 1) ≤ total d := by
    have h := sum_lower univ (f := d) fun i _ ↦ (hd i).1
    rw [card_univ] at h
    unfold total
    omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
    (card_le_card cover)).trans ?_
  rw [← pow_succ, mul_pow (#U ^ 2), mul_assoc ((#U ^ 2) ^ (#U + 1))]
  exact (scaled_union (shapes U (#U + 1)) t (fun _ p ↦ fixed_pattern (fun i ↦ (hd i).2) hn p)).trans
    (Nat.mul_le_mul_right _ (shapes_card U _))

def crowded (d : V → ℕ) (M : ℕ) : Finset (Graph V) :=
  (range (M + 1)).biUnion fun s ↦ (univ.powersetCard s).biUnion (overfull d)

/-- A bounded set with positive excess is rare. See `lem:local`. -/
theorem few_crowded (R M : ℕ) :
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ), (∀ i, 3 ≤ d i ∧ d i ≤ R) →
      M < Fintype.card V → Fintype.card V * #(crowded d M) ≤ C * #(graphs d) := by
  let c := ((M + 1) ^ 2 * (R ^ 3 + 2)) ^ (M + 1)
  refine ⟨(M + 1) * c, ?_⟩
  intro V _ d hd hn
  rw [mul_assoc]
  unfold crowded
  refine (scaled_union (range (M + 1)) (fun s ↦ (univ.powersetCard s).biUnion (overfull d))
    (a := Fintype.card V) (c := c * #(graphs d)) ?_).trans_eq (by rw [card_range])
  intro s hs
  refine sized_union s (overfull d) fun U hu ↦ ?_
  rw [mem_range] at hs
  rw [← hu]
  refine (overfull_bound hd U (by omega)).trans (Nat.mul_le_mul_right _ ?_)
  unfold c
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (show #U ≤ M + 1 by omega) 2)) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))

end PseudoCuts
