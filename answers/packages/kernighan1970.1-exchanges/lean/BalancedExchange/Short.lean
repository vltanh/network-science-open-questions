module

public import BalancedExchange.Bicolor

@[expose] public section
open Finset
namespace BalancedExchange

variable {V : Type} [DecidableEq V] [Fintype V]
  {A S T C X Y Z U W : Finset V} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}


def Rounded (d r : ℤ) : Prop := d - 1 ≤ 2 * r ∧ 2 * r ≤ d + 1

theorem Rounded.sign {d r : ℤ} (h : Rounded d r) : Between d r := by
  unfold Rounded at h
  unfold Between
  omega

omit [Fintype V] in
theorem Half.rounded {D : Finset V} (h : Half D (X ∪ Y) S) (sub : D ⊆ X ∪ Y)
    (dis : Disjoint X Y) : Rounded (delta X Y S) (delta (X ∩ D) (Y \ D) S) := by
  unfold Half at h
  unfold Rounded delta
  have sep := disjoint_left.mp dis
  have size : #(S ∩ (X ∪ Y)) = #(S ∩ X) + #(S ∩ Y) := by
    rw [show S ∩ (X ∪ Y) = (S ∩ X) ∪ (S ∩ Y) by ext; grind,
      card_union_of_disjoint (by rw [disjoint_left]; grind)]
  have red : #(S ∩ D) = #(S ∩ (X ∩ D)) + #(S ∩ (Y ∩ D)) := by
    rw [show S ∩ D = (S ∩ (X ∩ D)) ∪ (S ∩ (Y ∩ D)) by ext; grind,
      card_union_of_disjoint (by rw [disjoint_left]; grind)]
  have blue : #(S ∩ (Y \ D)) + #(S ∩ (Y ∩ D)) = #(S ∩ Y) := by
    rw [show S ∩ (Y \ D) = (S ∩ Y) \ (S ∩ (Y ∩ D)) by ext; grind,
      card_sdiff_add_card_eq_card (by grind)]
  omega

/-- A half matching preserves each surplus to the nearest integer,
    with the smaller of the two complementary sizes. See `lem:half`. -/
theorem half_matching (lam : Hierarchy L) (dis : Disjoint X Y) (sizes : #X = #Y) :
    ∃ U ⊆ X, ∃ W ⊆ Y, #U = #W ∧ #U ≤ #X / 2 ∧
      ∀ S ∈ L, Rounded (delta X Y S) (delta U W S) := by
  obtain ⟨D, sub, b⟩ := bicolor lam (X ∪ Y)
  have pick : ∃ A ⊆ X ∪ Y, #(X ∩ A) ≤ #X / 2 ∧
      ∀ S ∈ insert univ L, Half A (X ∪ Y) S := by
    by_cases h : #(X ∩ D) ≤ #X / 2
    · exact ⟨D, sub, h, b⟩
    · refine ⟨(X ∪ Y) \ D, sdiff_subset, ?_, fun S hs => (b S hs).complement sub⟩
      rw [show X ∩ ((X ∪ Y) \ D) = X \ (X ∩ D) by ext; grind]
      have := card_sdiff_add_card_eq_card (show X ∩ D ⊆ X by grind)
      omega
  obtain ⟨A, a, sz, ok⟩ := pick
  refine ⟨X ∩ A, inter_subset_left, Y \ A, sdiff_subset, ?_, sz,
    fun S hs => (ok S (mem_insert_of_mem hs)).rounded a dis⟩
  have total := (ok univ (mem_insert_self _ _)).rounded a dis
  simp only [Rounded, delta, univ_inter] at total
  omega

end BalancedExchange
