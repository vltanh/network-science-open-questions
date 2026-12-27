module

public import DimerLimit.Rates

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {a m : ℕ} {I : Type*} {c : Finset V → I} {r : I → ℝ}
variable [DecidableEq V] {k : ℕ}
variable [Fintype I]

theorem small_step (g : Pairs G) (d : Degree G a)
    (o : OrbitClasses G c) (hx : Edmonds G x) (f : ConstantOn G c x) (k : ℕ) :
    ∃ y, Box G y (limitPrice a k (Fintype.card I)) ∧
      ∀ L : ℝ, 0 ≤ L → ∀ z, Box G z L →
        cost G x y ≤ cost G x z + (#G : ℝ) *
          (radius k * (limitPrice a k (Fintype.card I) + L)) := by
  have h := shrink_deep g d hx k
  obtain ⟨y,p,q⟩ := realize_min g o (d.increase (by omega : a ≤ a+2+k)) h (f.shrink _ _)
  refine ⟨y,p,?_⟩
  intro L hp z hz
  refine (gap_estimate p hz (q z)).trans ?_
  apply add_le_add_right
  change (limitPrice a k (Fintype.card I) + L) * _ ≤ _
  have b := add_nonneg (limit_pos a k (Fintype.card I)).le hp
  exact (mul_le_mul_of_nonneg_left (shrink_error hx g a k) b).trans_eq (by ring)

/-- A bounded box suffices to approximate the full variational
formula, including profiles on the boundary of the matching polytope. -/
theorem boundary (g : Pairs G) (d : Degree G a) (o : OrbitClasses G c)
    (hx : Edmonds G x) (f : ConstantOn G c x) (k : ℕ) :
    ∃ y, Box G y (limitPrice a k (Fintype.card I)) ∧
      ∀ z, cost G x y ≤ cost G x z + (#G : ℝ) * errorTerm a k (Fintype.card I) := by
  let m := Fintype.card I
  let A (k : ℕ) := (small_step g d o hx f k).choose
  have b (k) : Box G (A k) (limitPrice a k m) := (small_step g d o hx f k).choose_spec.1
  have min (k j) (z : Finset V → ℝ) (hz : Box G z (limitPrice a j m)) :
      cost G x (A k) ≤ cost G x z + (#G : ℝ) *
        (radius k * (limitPrice a k m + limitPrice a j m)) :=
    (small_step g d o hx f k).choose_spec.2 _ (limit_pos _ _ _).le z hz
  refine ⟨A k,b k,?_⟩
  intro z
  obtain ⟨j,hj⟩ := price_room G z a k m
  induction j generalizing k with
  | zero =>
    refine (min k k z hj).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left (rate_base a k m) (Nat.cast_nonneg _)) _
  | succ j ih =>
    rw [show k + (j+1) = k+1+j by omega] at hj
    refine (min k (k+1) _ (b _)).trans ?_
    have step := ih (k+1) hj
    have s := mul_le_mul_of_nonneg_left (rate_step a k m) (Nat.cast_nonneg #G)
    change cost G x (A (k+1)) ≤ cost G x z + (#G : ℝ) * errorTerm a (k+1) m at step
    change _ ≤ cost G x z + (#G : ℝ) * errorTerm a k m
    linarith

end DimerLimit
