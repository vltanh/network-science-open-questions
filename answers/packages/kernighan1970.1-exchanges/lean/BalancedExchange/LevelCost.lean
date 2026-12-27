module

public import BalancedExchange.Profile

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}
  {p q : Lane n B → Option B}

def Filled (f : Fin n → B) (a : Fin (n-1)) (q : Lane n B → Option B) : Prop :=
  Trade initial q (Sum.inr a) (lastLeaf f a) ∧
    ∀ t i, tally q (stair f a t) i = (t.val : ℤ)+1

theorem blank_trade (tr : Trade initial q (Sum.inr a) (lastLeaf f a)) (t : Fin n) :
    blank q (stair f a t) = 0 := by
  have h := tr.diff (by rfl) (by simp [lastLeaf, initial]) (stair f a t)
  rw [initial_blank_stair, step, ite_eq_left (mem_inr.mpr rfl),
    ite_eq_right (last_out f a t)] at h
  omega

theorem trade_total (tr : Trade initial q (Sum.inr a) (lastLeaf f a)) (t : Fin n) :
    (∑ i, tally q (stair f a t) i) = ∑ _ : B, ((t.val : ℤ)+1) := by
  have h := count_total q (stair f a t)
  rw [blank_trade tr, stair_total, zero_add] at h
  exact h

omit [DecidableEq B] in
theorem variance (x : B → ℤ) (m : ℤ) (same : (∑ i, x i) = ∑ _ : B, m) :
    squares x = (∑ _ : B, m^2) + ∑ i, (x i - m)^2 := by
  have zero : (∑ i, (x i - m)) = 0 := by rw [sum_sub_distrib, same, sub_self]
  have h (i : B) : x i ^ 2 = m ^ 2 + (x i - m)^2 + 2*m*(x i-m) := by ring
  rw [squares]
  simp_rw [h]
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, zero, mul_zero, add_zero]

theorem trade_variance (tr : Trade initial q (Sum.inr a) (lastLeaf f a)) (t : Fin n) :
    value q (stair f a t) =
      (value initial (stair f a t) + 2*t.val) +
      ∑ i, (tally q (stair f a t) i - ((t.val : ℤ)+1))^2 := by
  rw [stair_value, value, blank_trade tr, variance _ _ (trade_total tr t)]
  simp

omit [DecidableEq B] in
theorem variance_zero {x : B → ℤ} {m : ℤ} (le : (∑ i, (x i - m)^2) ≤ 0) (j : B) :
    x j = m := by
  have h := (single_le_sum (f := fun i => (x i-m)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans le
  have zero := le_antisymm h (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp zero)

theorem fill_trade [Nonempty B] (tr : Trade initial q (Sum.inr a) (lastLeaf f a))
    (ok : ∀ S ∈ stairs f a, Equitable q S) : Filled f a q := by
  refine ⟨tr, fun t i => ?_⟩
  have total := trade_total tr t
  have le := equi_min (ok _ (stair_member f a t)) total
  rw [variance _ _ total] at le
  dsimp only [squares] at le
  exact variance_zero (by omega) i

theorem no_trade [Nonempty B] (eq : block q none = block initial none) (a : Fin (n-1))
    (f : Fin n → B) (S : Finset (Lane n B)) (hs : S ∈ stairs f a) :
    square initial S ≤ square q S := by
  have b : blank initial S = blank q S := by rw [blank, blank, countAt, countAt, eq]
  have h := count_total q S
  have g := count_total initial S
  have same : (∑ i, tally initial S i) = ∑ i, tally q S i := by omega
  have le := equi_min (initial_even f a S hs) same
  rw [square_parts, square_parts, b]
  exact Int.cast_le.mpr (by omega)

end BalancedExchange
