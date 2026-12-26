module

public import OddDiameter.Ball

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} {G : V → Finset V} {H : Finset V} {x y z : V} {n k T t : ℕ}

noncomputable def marked (G : V → Finset V) (H : Finset V) (t : ℕ) :=
  (shell G H t).filter fun v => Branch G v ∨ ¬ ∃ u ∈ shell G H 0, Run G u v t

lemma mem_marked {v : V} : v ∈ marked G H t ↔
    v ∈ shell G H t ∧ (Branch G v ∨ ¬ ∃ u ∈ shell G H 0, Run G u v t) := mem_filter

lemma marked_next (h : Within G n) (H : Finset V) (t : ℕ) :
    marked G H (t+1) ⊆ ((marked G H t).biUnion G) ∪
      ((shell G H (t+1)).filter (Branch G)) := by
  intro v hv
  obtain ⟨hm, he⟩ := mem_filter.mp hv
  by_cases hb : Branch G v
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hm, hb⟩))
  obtain ⟨u, hu, hx⟩ := mem_biUnion.mp (shell_next G H t hm)
  refine mem_union.mpr (.inl (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨hu, ?_⟩, hx⟩))
  by_cases hn : Branch G u
  · exact .inl hn
  obtain ⟨w, hw⟩ := h.singleton hn
  rw [hw, mem_singleton] at hx
  subst w
  exact .inr fun ⟨a, hm, ha⟩ => he.resolve_left hb ⟨a, hm, ha.snoc hw⟩

lemma branch_budget (G : V → Finset V) (S : Finset V) :
    (S.filter (Branch G)).card ≤ ∑ v ∈ S, load G v := by
  rw [card_filter]
  apply sum_le_sum
  intro v _
  unfold Branch load
  split <;> omega

lemma marked_load (h : Within G n) (H : Finset V) (t : ℕ) :
    (marked G H t).card + (∑ v ∈ shell G H t, load G v) + 2 * (∑ v ∈ H, load G v) ≤
      2 * (∑ v ∈ ball G H (t+1), load G v) := by
  induction t with
  | zero =>
    have hb : (marked G H 0).card ≤ (∑ v ∈ shell G H 0, load G v) := by
      apply le_trans _ (branch_budget _ _)
      apply card_le_card
      intro v hv
      obtain ⟨hm, he⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hm, he.resolve_right (fun hn => hn ⟨v, hm, .stop _⟩)⟩
    have hh := shell_load G H 0
    rw [ball] at hh
    omega
  | succ t ih =>
    have hh := (card_le_card (marked_next h H t)).trans (card_union_le _ _)
    have hm := step_load h (marked G H t)
    have hs : (∑ v ∈ marked G H t, load G v) ≤ ∑ v ∈ shell G H t, load G v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have hb := branch_budget G (shell G H (t+1))
    have hq := shell_load G H (t+1)
    omega

variable [Fintype V]

noncomputable def tips (G : V → Finset V) (H : Finset V) (t : ℕ) :=
  shell G H t \ marked G H t

lemma last_width (h : Within G n) (H : Finset V) (t : ℕ) :
    (shell G H t).card + 2 * (∑ v ∈ H, load G v) ≤ 2 * excess G + (tips G H t).card := by
  have hm : (tips G H t).card + (marked G H t).card = (shell G H t).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hb := marked_load h H t
  have ht : (∑ v ∈ ball G H (t+1), load G v) ≤ excess G :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

theorem ball_bound (hk : 2 ≤ k) (h : Within G n) (H : Finset V) :
    2 * (ball G H k).card + excess G ≤ 2 * k * excess G + (2*k+1) * H.card +
      (tips G H (k-1)).card := by
  obtain ⟨s, hs⟩ : ∃ s, k = s+2 := ⟨k-2, by omega⟩
  subst k
  have h₁ := growth h H s
  have h₂ := width_bound h H (s+1)
  have h₃ := last_width h H (s+1)
  have h₄ := shell_card G H (s+1)
  have h₅ := shell_width h H 0
  rw [ball] at h₅
  rw [show s+2-1 = s+1 by omega]
  nlinarith

end OddDiameter
