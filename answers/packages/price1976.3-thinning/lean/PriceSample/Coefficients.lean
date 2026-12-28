module

public import PriceSample.Operations

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


variable {c : ℝ} {x : ℕ → ℝ}

lemma level_next (x : ℕ → ℝ) (k j : ℕ) :
    level x (k+1) j = level x k j - level x k (j+1) := rfl

/-- Successive differences move the second beta argument up by one. See `lem:level`. -/
theorem levelProfile {c : ℝ} {x : ℕ → ℝ} (hc : 0 < c) (hx : Profile c x) (k : ℕ) :
    Profile (c+k) (level x k) := by
  induction k with
  | zero => simpa [level] using hx
  | succ k ih =>
    intro j
    have h := (ih j).2
    have f := (ih (j+1)).2
    rw [level_next,level_next]
    constructor
    · apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ j+1 by positivity)
      have u : 0 < (c+k)*level x k (j+1) := mul_pos (by positivity) (ih _).1
      linarith only [u,h]
    · push_cast at f ⊢
      linear_combination h - f

private def A (x : ℕ → ℝ) (d j i : ℕ) := weight 1 (j+d) i * x (j+i)

private def B (x : ℕ → ℝ) (c : ℝ) (d j i : ℕ) := rise (c-d) i * level x i j

private lemma next_A (x : ℕ → ℝ) (d j i : ℕ) :
    (i+1:ℝ)*A x d j (i+1) = (j+d+1:ℝ)*A x d (j+1) i := by
  rw [A,A,← mul_assoc,weight_next, show j+d+1 = j+1+d by omega,
    show j+(i+1)=j+1+i by omega, one_mul, mul_assoc, Nat.cast_add]

private lemma op_A (x : ℕ → ℝ) (d j i : ℕ) :
    op (A x d j) i = (j+d+1:ℝ)*diff (A x d (j+1)) i := by
  rw [op, next_A]
  cases i with
  | zero => simp [diff]
  | succ i => rw [diff,Nat.cast_succ,next_A,mul_sub]

private lemma op_B (hc : 0 < c) (hx : Profile c x) (d j i : ℕ) :
    op (B x c d j) i =
      (c-1-(j+d))*B x c d j i + (j+d+1:ℝ)*B x c d (j+1) i := by
  rw [op,B,B,B,← mul_assoc,rise_step,level_next]
  linear_combination -(rise (c-d) i) * (levelProfile hc hx i j).2

private lemma op_product {f h : ℕ → ℝ} (r a u : ℝ)
    (hf : ∀ i, op f i = r*f i + u*h i) (n : ℕ) :
    op (product f (rise a)) n =
      (r+a)*product f (rise a) n + u*product h (rise a) n := by
  rw [product_rule,product,product,product,product,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf,op_rise]
  ring

/-- The Cauchy products for direct sampling and mixing over shifts coincide. See `thm:product`. -/
theorem productIdentity (d : ℕ) {c : ℝ} {x : ℕ → ℝ} (hc : 0 < c)
    (hx : Profile c x) (j : ℕ) :
    product (fun i => weight 1 (j+d) i * x (j+i)) (rise (c-1)) =
    product (fun i => rise (c-d) i * level x i j) (rise (j+d)) := by
  let P j := product (A x d j) (rise (c-1))
  let Q j := product (B x c d j) (rise (j+d))
  suffices P = Q from congrFun this j
  apply same_coefficients (r:=c-1) (u:=fun j => j+d+1)
  · intro l
    simp [P,Q,product_zero,A,B,rise_zero,level,weight]
  · intro l i
    have e : ∀ n, op (A x d l) n =
        0*A x d l n + (l+d+1:ℝ)*diff (A x d (l+1)) n := by
      intro n
      simp only [zero_mul, zero_add, op_A]
    have v := op_product 0 (c-1) (l+d+1) e i
    rw [zero_add,product_diff_left] at v
    exact v
  · intro l i
    have v := op_product (c-1-(l+d)) (l+d) (l+d+1) (op_B hc hx d l) i
    rw [sub_add_cancel] at v
    unfold Q
    rw [← product_diff_right, Nat.cast_add, Nat.cast_one,
      show (l:ℝ)+1+d = l+d+1 by ring, rise_diff]
    exact v

end PriceSample
