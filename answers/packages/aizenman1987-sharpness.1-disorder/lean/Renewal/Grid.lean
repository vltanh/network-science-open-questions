module

public import Renewal.Walls

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Renewal

variable {V : Type}

private theorem mem_groups {I J : Type} {S t : Finset I} {c : I → J} {k : ℕ}
    (h : t ⊆ S) (hc : t.card = k) (hj : ∃ j, ∀ i ∈ t, c i = j) :
    t ∈ groups S c k :=
  mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h, hc⟩, hj⟩

private theorem groups_card {I J : Type} (S : Finset I) (c : I → J) (k : ℕ) :
    (groups S c k).card ≤ S.card ^ k := by
  apply (card_filter_le _ _).trans
  rw [card_powersetCard]
  exact Nat.choose_le_pow _ _

/-- Bound the event mass by counting the possible monochromatic exit sets. See `lem:mesh`. -/
theorem mesh {I J Ω : Type} [Fintype J] [Nonempty J]
    (S : Finset I) (c : I → J) (A : Finset Ω) (w : Ω → ℝ)
    (E : Ω → Finset I) (k : ℕ) (p : ℝ)
    (hw : ∀ x ∈ A, 0 ≤ w x) (he : ∀ x ∈ A, E x ⊆ S)
    (hk : ∀ x ∈ A, Fintype.card J * k ≤ (E x).card)
    (hp : 0 ≤ p)
    (hb : ∀ t ∈ groups S c k, (∑ x ∈ A.filter (fun x => t ⊆ E x), w x) ≤ p^k) :
    ∑ x ∈ A, w x ≤ ((S.card : ℝ) * p)^k := by
  classical
  have hx : ∀ x ∈ A, ∃ t ∈ groups S c k, t ⊆ E x := by
    intro x h
    obtain ⟨j, _, hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := E x) (t := univ) (f := c) (n := k) (fun i _ => mem_univ _)
      univ_nonempty (by simpa using hk x h)
    obtain ⟨t, ht, ht'⟩ := exists_subset_card_eq hj
    have he' : t ⊆ E x := ht.trans (filter_subset _ _)
    exact ⟨t, mem_groups (he'.trans (he x h)) ht'
      ⟨j, fun i hi => (mem_filter.mp (ht hi)).2⟩, he'⟩
  calc
    _ ≤ ∑ x ∈ A, ∑ t ∈ groups S c k, (if t ⊆ E x then w x else 0) := by
      apply sum_le_sum
      intro x h
      obtain ⟨t, ht, ht'⟩ := hx x h
      apply le_trans _ (single_le_sum (f := fun t => if t ⊆ E x then w x else 0)
        (fun t _ => by split <;> simp [hw x h]) ht)
      simp [ht']
    _ ≤ ∑ _ ∈ groups S c k, p ^ k := by
      rw [sum_comm]
      apply sum_le_sum
      intro t ht
      rw [← sum_filter]
      exact hb t ht
    _ ≤ _ := by
      have hb' := groups_card S c k
      rw [sum_const, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb') (pow_nonneg hp k)

end Renewal
