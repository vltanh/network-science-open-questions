module

public import BalancedExchange.Gates

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}
  {p q : Lane n B → Option B}

def premium (n : ℕ) : ℝ := 1 + ∑ t : Fin n, 2 * (t.val : ℝ)

def heightCost (f : Fin n → B) (a : Fin (n-1)) (q : Lane n B → Option B) :=
  energy (stairs f a) (fun _ => 1) q

def scale (f : Fin n → B) (a : Fin (n-1)) : ℝ :=
  premium n + heightCost f a initial + n + 1

def fare (f : Fin n → B) (a : Fin (n-1)) : Lane n B → ℝ :=
  toll (block initial none) (Sum.inr a) (lastLeaf f a) (scale f a) (premium n)

def score (f : Fin n → B) (a : Fin (n-1)) (q : Lane n B → Option B) :=
  objective (stairs f a) (fun _ => 1) (fare f a) q

def penalties (f : Fin n → B) (a : Fin (n-1)) (q : Lane n B → Option B) : ℤ :=
  ∑ t : Fin n, ∑ i, (tally q (stair f a t) i - ((t.val : ℤ)+1))^2

theorem premium_pos (n : ℕ) : 0 < premium n := by unfold premium; positivity

theorem height_nn (f : Fin n → B) (a : Fin (n-1)) (q : Lane n B → Option B) :
    0 ≤ heightCost f a q := by
  unfold heightCost energy square
  positivity

theorem scale_big (f : Fin n → B) (a : Fin (n-1)) :
    premium n < scale f a ∧ (n : ℝ) < scale f a := by
  unfold scale
  have := height_nn f a initial
  have := premium_pos n
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem fare_limit (f : Fin n → B) (a : Fin (n-1)) (x : Lane n B) :
    0 ≤ fare f a x ∧ fare f a x ≤ 2 * scale f a :=
  toll_range _ _ _ _ (scale_big f a).1 (premium_pos n).le

theorem first_price (f : Fin n → B) (a : Fin (n-1)) :
    score f a initial = scale f a + premium n + heightCost f a initial := by
  rw [score, objective, fare,
    toll_here (v := lastLeaf f a) (u := Sum.inr a) (A := block initial none)
      (in_block.mpr rfl) (by simp [in_block, lastLeaf, initial])]
  rfl

theorem height_bill (tr : Trade initial q (Sum.inr a) (lastLeaf f a)) :
    heightCost f a q =
      heightCost f a initial + (∑ t : Fin n, 2 * (t.val : ℝ)) + (penalties f a q : ℝ) := by
  unfold heightCost energy stairs penalties
  rw [sum_image (stair_inj f a).injOn, sum_image (stair_inj f a).injOn, Int.cast_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [one_mul, one_mul, square_parts, square_parts]
  change (↑(value q _) : ℝ) = ↑(value initial _) + _ + _
  rw [trade_variance tr]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]

theorem bill (tr : Trade initial q (Sum.inr a) (lastLeaf f a)) :
    score f a initial - score f a q = 1 - (penalties f a q : ℝ) := by
  rw [first_price, score, objective, tr, fare,
    toll_there (v := lastLeaf f a) (u := Sum.inr a) (A := block initial none)
      (in_block.mpr rfl) (by simp [in_block, lastLeaf, initial])]
  change _ - (scale f a + heightCost f a q) = _
  rw [height_bill tr, premium]
  ring

theorem filled_gain (fill : Filled f a q) : score f a initial - score f a q = 1 := by
  rw [bill fill.1]
  simp [penalties, fill.2]

end BalancedExchange
