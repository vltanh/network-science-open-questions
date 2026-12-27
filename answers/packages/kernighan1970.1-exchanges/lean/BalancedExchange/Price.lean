module

public import BalancedExchange.Rates

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}
  {c : Finset V → ℝ} {fee : V → ℝ} {l h : Finset V → B} {g : ℝ}

def price (L : Finset (Finset V)) (c : Finset V → ℝ) (fee : V → ℝ)
    (p : V → Option B) (l h : Finset V → B) (U W : Finset V) : ℝ :=
  ((∑ x ∈ U, fee x) - ∑ x ∈ W, fee x) +
    ∑ S ∈ L, c S * (↑(rate (blank p S) (tally p S (l S)) (tally p S (h S)) (delta U W S)) : ℝ)

omit [Fintype V] in
theorem parts_sdiff (A C : Finset V) : A \ C = A \ (A ∩ C) ∧ C \ A = C \ (A ∩ C) := by
  constructor <;> ext <;> grind

omit [Fintype V] in
theorem sdiff_count (A C S : Finset V) : delta (A \ C) (C \ A) S = delta A C S := by
  obtain ⟨l, r⟩ := parts_sdiff A C
  rw [delta, delta, l, r, show S ∩ (A \ (A ∩ C)) = (S ∩ A) \ (S ∩ (A ∩ C)) by ext; grind,
    show S ∩ (C \ (A ∩ C)) = (S ∩ C) \ (S ∩ (A ∩ C)) by ext; grind]
  have h₁ := card_sdiff_add_card_eq_card (show S ∩ (A ∩ C) ⊆ S ∩ A by grind)
  have h₂ := card_sdiff_add_card_eq_card (show S ∩ (A ∩ C) ⊆ S ∩ C by grind)
  omega

omit [Fintype V] in
theorem sdiff_fees (A C : Finset V) (f : V → ℝ) :
    (∑ x ∈ A \ C, f x) - ∑ x ∈ C \ A, f x = (∑ x ∈ A, f x) - ∑ x ∈ C, f x := by
  obtain ⟨l, r⟩ := parts_sdiff A C
  rw [l, r, sum_sdiff_eq_sub (show A ∩ C ⊆ A by grind),
    sum_sdiff_eq_sub (show A ∩ C ⊆ C by grind)]
  ring

omit [Nonempty B] in
theorem price_bound (old : ∀ S ∈ L, Equitable p S) (pos : ∀ S ∈ L, 0 ≤ c S)
    (lo : ∀ S, Low p S (l S)) (hi : ∀ S, High p S (h S)) (q : V → Option B) :
    objective L c fee p - objective L c fee q ≤
      price L c fee p l h (block p none \ block q none) (block q none \ block p none) := by
  rw [price, sdiff_fees, objective, objective, add_sub_add_comm, energy,
    energy, ← sum_sub_distrib]
  refine add_le_add (le_refl _) (sum_le_sum fun S hs => ?_)
  rw [← mul_sub, sdiff_count, square_parts, square_parts, ← Int.cast_sub]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr
    (rate_bound (old S hs) (lo S) (hi S) q)) (pos S hs)

omit [Fintype B] [Nonempty B] in
theorem Trade.fees (hu : p u = none) (hv : p v ≠ none) (tr : Trade p q u v) (fee : V → ℝ) :
    (∑ x ∈ block p none, fee x) - ∑ x ∈ block q none, fee x = fee u - fee v := by
  have m := in_block.mpr hu
  rw [tr, sum_insert (by simp [in_block, hv])]
  linarith [add_sum_erase (block p none) fee m]

theorem price_drop (c : Finset V → ℝ) (fee : V → ℝ) (old : ∀ S ∈ L, Equitable p S)
    (lo : ∀ S, Low p S (l S)) (hi : ∀ S, High p S (h S))
    (hu : p u = none) (hv : p v ≠ none) (tr : Trade p q u v)
    (even : ∀ S ∈ L, Equitable q S) (uu : u ∈ U) (vv : v ∈ W)
    (step_ok : ∀ S ∈ L, Between (delta U W S) (step u v S)) :
    price L c fee p l h U W - price L c fee p l h (U.erase u) (W.erase v) =
      objective L c fee p - objective L c fee q := by
  rw [price, price, add_sub_add_comm, objective, objective, add_sub_add_comm
    (∑ x ∈ block p none, fee x), tr.fees hu hv, energy, energy,
    ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  · linarith [add_sum_erase U fee uu, add_sum_erase W fee vv]
  refine sum_congr rfl fun S hs => ?_
  rw [← mul_sub, ← mul_sub, ← Int.cast_sub, residual S uu vv, rate_step _ _ _ (step_ok S hs),
    square_parts, square_parts, ← Int.cast_sub, ← tr.diff hu hv]
  congr 2
  symm
  apply rate_exact (old S hs) (even S hs) (lo S) (hi S) <;>
    rw [tr.diff hu hv, step] <;> split_ifs <;> decide

end BalancedExchange
