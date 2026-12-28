module

public import PriceSample.Compare

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


/-- Coefficients after multiplication by one minus the series variable. -/
def diff (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n+1 => f (n+1) - f n

/-- Formal differentiation followed by multiplication by one minus the variable. -/
def op (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n+1 : ℝ)*f (n+1) - n*f n

lemma product_zero (f g : ℕ → ℝ) : product f g 0 = f 0 * g 0 := by
  simp [product]

lemma product_diff_left (f g : ℕ → ℝ) :
    product (diff f) g = diff (product f g) := by
  ext n
  cases n with
  | zero => simp [product_zero, diff]
  | succ n =>
    simp only [diff, product, Finset.Nat.sum_antidiagonal_succ,
      sub_mul, Finset.sum_sub_distrib, add_sub_assoc]

lemma product_diff_right (f g : ℕ → ℝ) :
    product f (diff g) = diff (product f g) := by
  ext n
  cases n with
  | zero => simp [product_zero, diff]
  | succ n =>
    simp only [diff, product, Finset.Nat.sum_antidiagonal_succ',
      mul_sub, Finset.sum_sub_distrib, add_sub_assoc]

lemma product_rule (f g : ℕ → ℝ) (n : ℕ) :
    op (product f g) n = product (op f) g n + product f (op g) n := by
  let u (i : ℕ × ℕ) := (i.1 : ℝ)*f i.1 * g i.2
  let v (i : ℕ × ℕ) := (i.2 : ℝ)*f i.1 * g i.2
  have eq (m : ℕ) : (m : ℝ)*product f g m =
      ∑ i ∈ Finset.antidiagonal m, u i + ∑ i ∈ Finset.antidiagonal m, v i := by
    rw [product, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mem_antidiagonal.mp hi, Nat.cast_add]
    dsimp [u,v]
    ring
  rw [op, ← Nat.cast_one (R:=ℝ), ← Nat.cast_add, eq, eq,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ' (f:=v)]
  have u0 : u (0,n+1) = 0 := by simp [u]
  have v0 : v (n+1,0) = 0 := by simp [v]
  rw [u0, v0, zero_add, zero_add, product, product,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [op,u,v]
  push_cast
  ring

lemma rise_zero (a : ℝ) : rise a 0 = 1 := rfl

lemma rise_step (a : ℝ) (n : ℕ) :
    (n+1:ℝ) * rise a (n+1) = (a+n)*rise a n := by
  change (n+1:ℝ)*((a+n)*rise a n/(n+1)) = _
  field_simp

lemma op_rise (a : ℝ) (n : ℕ) : op (rise a) n = a*rise a n := by
  rw [op,rise_step]
  ring

lemma rise_choose (s : ℕ) : rise (s+1 : ℝ) = weight 1 s := by
  ext n
  induction n with
  | zero => simp [rise_zero, weight]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (n+1:ℝ) ≠ 0)
    rw [rise_step, ih, step]
    ring

lemma rise_diff (a : ℝ) : diff (rise (a+1)) = rise a := by
  have h (n : ℕ) : a*rise (a+1) n = (a+n)*rise a n := by
    induction n with
    | zero => simp [rise_zero]
    | succ n ih =>
      apply mul_left_cancel₀ (by positivity : (n+1:ℝ) ≠ 0)
      rw [mul_left_comm, rise_step, mul_left_comm (n+1:ℝ), rise_step]
      push_cast
      linear_combination (a+1+n) * ih
  ext n
  cases n with
  | zero => simp [diff, rise_zero]
  | succ n =>
    rw [diff]
    apply mul_left_cancel₀ (by positivity : (n+1:ℝ) ≠ 0)
    rw [mul_sub, rise_step, rise_step]
    linear_combination h n

lemma same_coefficients {A B : ℕ → ℕ → ℝ} {r : ℝ} {u : ℕ → ℝ}
    (init : ∀ j, A j 0 = B j 0)
    (ha : ∀ j i, op (A j) i = r*A j i + u j*diff (A (j+1)) i)
    (hb : ∀ j i, op (B j) i = r*B j i + u j*diff (B (j+1)) i) : A = B := by
  suffices ∀ i j, A j i = B j i from funext fun j => funext fun i => this i j
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j
    cases i with
    | zero => exact init j
    | succ i =>
      have h : diff (A (j+1)) i = diff (B (j+1)) i := by
        cases i with
        | zero => exact init _
        | succ i => rw [diff,diff,ih _ (by omega),ih i (by omega)]
      have e := ha j i
      have f := hb j i
      unfold op at e f
      rw [h, ih i (by omega)] at e
      apply mul_left_cancel₀ (by positivity : (i+1:ℝ) ≠ 0)
      linarith only [e,f]

end PriceSample
