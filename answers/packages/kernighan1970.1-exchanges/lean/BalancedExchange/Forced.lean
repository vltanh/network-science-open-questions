module

public import BalancedExchange.StairPrice

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}
  {p q : Lane n B → Option B}

theorem membership_limit (hq : Reserved q n) (better : score f a q < score f a initial) :
    block q none = block initial none ∨ Trade initial q (Sum.inr a) (lastLeaf f a) := by
  have sz : #(block q none) = #(block (initial (n := n) (B := B)) none) := by
    rw [initial_blank, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    have := hq.1
    omega
  apply toll_limit (u := Sum.inr a) (v := lastLeaf f a) (in_block.mpr rfl)
    (by simp [lastLeaf, in_block, initial]) sz (scale_big f a).1 (premium_pos n).le
  rw [first_price] at better
  change (∑ x ∈ block q none, fare f a x) + heightCost f a q < _ at better
  change (∑ x ∈ block q none, fare f a x) < _
  have h : scale f a = premium n + heightCost f a initial + (n:ℝ) + 1 := rfl
  linarith [height_nn f a q, Nat.cast_nonneg (α := ℝ) n]

/-- An improving assignment must trade the specified leaves and
    fill every ordinary prefix exactly. See `lem:forced`. -/
theorem forced [Nonempty B] (hq : Reserved q n) :
    score f a q < score f a initial ↔ Filled f a q := by
  constructor
  · intro better
    rcases membership_limit hq better with eq | tr
    · rw [score, score, objective, objective, eq] at better
      have le : energy (stairs f a) (fun _ => 1) initial ≤ energy (stairs f a) (fun _ => 1) q :=
        sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (no_trade eq a f S hs) zero_le_one
      linarith
    have lt : (penalties f a q : ℝ) < 1 := by linarith [bill tr]
    have exactBill : penalties f a q < 1 := by exact_mod_cast lt
    refine ⟨tr, fun t i => ?_⟩
    have le := single_le_sum (f := fun t : Fin n =>
        ∑ b, (tally q (stair f a t) b - ((t.val : ℤ)+1))^2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ t)
    unfold penalties at exactBill
    exact variance_zero (by omega) i
  · intro fill
    linarith [filled_gain fill]

theorem existence [Nonempty B] (f : Fin n → B) (a : Fin (n-1)) :
    ∃ q, Reserved q n ∧ Filled f a q ∧ edits initial q ≤ n+1 := by
  have hn : 2 ≤ n := by have := a.isLt; omega
  obtain ⟨q, hq, tr, ok, size⟩ := realize (stairs_lam f a) (initial_reserved hn)
    (initial_even f a) (u := Sum.inr a) (v := lastLeaf f a) rfl (by simp [lastLeaf, initial])
  exact ⟨q, hq, fill_trade tr ok, size⟩

def stairGraph (f : Fin n → B) (a : Fin (n-1)) (u v : Lane n B) : ℝ :=
  if u = v then 0 else template (fun _ => scale f a) (stairs f a) (fun _ => 1) u v

noncomputable def incident (f : Fin n → B) (a : Fin (n-1)) (v : Lane n B) : ℝ :=
  scale f a - fare f a v / 2

theorem stair_rep (f : Fin n → B) (a : Fin (n-1)) :
    Represents (stairGraph f a) (fun _ => scale f a) (stairs f a) (fun _ => 1) :=
  fun _ _ ne => ite_eq_right ne

theorem stair_symmetric (f : Fin n → B) (a : Fin (n-1)) (u v : Lane n B) :
    stairGraph f a u v = stairGraph f a v u := by
  by_cases e : u = v
  · rw [e]
  rw [stair_rep f a u v e, stair_rep f a v u (Ne.symm e)]
  congr 1
  exact sum_congr rfl fun _ _ => by split_ifs <;> grind

theorem stair_pos (f : Fin n → B) (a : Fin (n-1)) (u v : Lane n B) :
    0 ≤ stairGraph f a u v := by
  by_cases e : u = v
  · simp [stairGraph, e]
  rw [stair_rep f a u v e]
  have le : (∑ S ∈ stairs f a, if u ∈ S ∧ v ∈ S then (1:ℝ) else 0) ≤
      ∑ _ ∈ stairs f a, (1:ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
  rw [sum_const, nsmul_eq_mul, mul_one, stairs, card_image_of_injective _ (stair_inj f a),
    card_univ, Fintype.card_fin] at le
  dsimp only [stairs]
  linarith [(scale_big f a).2, Nat.cast_nonneg (α := ℝ) n]

theorem stair_difference (f : Fin n → B) (a : Fin (n-1)) (hq : Reserved q n) :
    augmented (stairGraph f a) (incident f a) initial - augmented (stairGraph f a) (incident f a) q =
      score f a initial - score f a q := by
  have hn : 2 ≤ n := by have := a.isLt; omega
  rw [distinguished_difference (stair_rep f a) (initial_reserved hn) hq,
    show (fun v => 2 * (scale f a - incident f a v)) = fare f a by
      funext v; unfold incident; ring]
  rfl

end BalancedExchange
