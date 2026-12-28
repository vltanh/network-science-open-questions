module

public import ExcessFraction.Matching

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcessFraction


/-- Taylor expansion at x and a telescoping product give the discrete fraction. See `thm:discrete`. -/
theorem discrete (f : ℝ → ℝ) (q x : ℝ) (hf : ∀ i : ℕ, f (q^i*x) ≠ 0)
    (ht : HasSum (fun k : ℕ => weight q x k * f (q^k*x)) (f (q*x))) :
    ratio f q x (1,0) = 1 / (1 - ∑' i : ℕ, weight q x (i+1) *
      ∏ j ∈ range i, ratio f q (q^(j+1)*x) (1,0)) := by
  have h₀ : f x ≠ 0 := by simpa using hf 0
  have h₁ : f (q*x) ≠ 0 := by simpa using hf 1
  have telescope (i : ℕ) : (∏ j ∈ range i, ratio f q (q^(j+1)*x) (1,0)) =
      f (q^(i+1)*x) / f (q*x) := by
    induction i with
    | zero => simp [h₁]
    | succ i ih =>
      rw [prod_range_succ, ih]
      simp only [ratio, mul_one, add_zero, one_mul]
      rw [← mul_assoc, ← pow_succ']
      field_simp [hf (i+1)]
  have u := ((hasSum_nat_add_iff' 1).mpr ht).div_const (f (q*x))
  have hu := u.tsum_eq
  simp only [sum_range_one, show weight q x 0 = 1 by simp [weight], pow_zero,
    one_mul] at hu
  simp_rw [telescope, ← mul_div_assoc]
  rw [hu]
  simp only [ratio, mul_one, add_zero, one_mul]
  rw [show 1-(f (q*x)-f x)/f (q*x) = f x / f (q*x) by field_simp; ring]
  rw [div_eq_iff h₀, one_div, inv_div, div_mul_cancel₀ _ h₀]

private def partialExp (m : ℕ) := ∑ j ∈ range (m+1), 1/(j.factorial:ℝ)

private theorem tail (m : ℕ) (hm : 0 < m) :
    1/(((m:ℝ)+1)*m.factorial) ≤ Real.exp 1 - partialExp m ∧
    Real.exp 1 - partialExp m ≤ 1/((m:ℝ)*m.factorial) := by
  have h : 0 < (m:ℝ) := by positivity
  have f : 0 < (m.factorial:ℝ) := by positivity
  have lo := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) (m+1+1)
  rw [sum_range_succ] at lo
  simp only [one_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at lo
  have hi := Real.exp_bound' (x := 1) (by norm_num) le_rfl (n := m+1) (by omega)
  simp only [one_pow, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hi
  unfold partialExp
  refine ⟨by linarith, (sub_le_iff_le_add'.mpr hi).trans ?_⟩
  field_simp
  nlinarith

private theorem line (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 ≤ c) (i : ℕ) (hi : i < m) :
    (∏ j ∈ range i, ((m:ℝ)-j-1+c)/((m:ℝ)-j+c)) = ((m:ℝ)+c-i)/((m:ℝ)+c) := by
  induction i with
  | zero =>
    have h : 0 < (m:ℝ)+c := by positivity
    simp [h.ne']
  | succ i ih =>
    rw [prod_range_succ, ih (by omega), Nat.cast_succ]
    have h : (i:ℝ) < m := by exact_mod_cast (show i < m by omega)
    have hn : 0 < (m:ℝ) - i + c := by linarith
    field_simp
    ring

private def average (m : ℕ) (c : ℝ) := ∑ i ∈ range m,
  (((m:ℝ)+c-i)/((m:ℝ)+c)) / (i+1).factorial

private theorem mean (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 ≤ c) :
    average m c = partialExp m - 1 - 1/((m:ℝ)+c) + 1/(((m:ℝ)+c)*m.factorial) := by
  have h : 0 < (m:ℝ)+c := by positivity
  have he : ∑ i ∈ range m, (1:ℝ) / (i+1).factorial = partialExp m - 1 := by
    unfold partialExp
    rw [sum_range_succ']
    simp
  have h₁ : ∑ i ∈ range m, (1:ℝ) / i.factorial = partialExp m - 1/(m.factorial:ℝ) := by
    unfold partialExp
    rw [sum_range_succ]
    ring
  calc
    _ = ∑ i ∈ range m, (((1:ℝ) + 1/((m:ℝ)+c)) * (1/(i+1).factorial) -
        (1/((m:ℝ)+c)) * (1/i.factorial)) := by
      apply sum_congr rfl
      intro i _
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, he, h₁]
      field_simp
      ring

private def cost (m : ℕ) := ∑ i ∈ range m,
  (∏ j ∈ range i, passage 1 (m-j-1) (Real.exp 1)⁻¹) / (i+1).factorial

private theorem pay (n : ℕ) :
    passage 1 (n+1) (Real.exp 1)⁻¹ = 1 / (Real.exp 1 - cost (n+1)) := by
  have idx (j : ℕ) : n+1-j-1 = n-j := by omega
  rw [passage]
  simp only [one_pow, one_mul, cost, idx]
  have aux (a : ℝ) : (Real.exp 1)⁻¹ / (1 - (Real.exp 1)⁻¹*a) = 1 / (Real.exp 1 - a) := by
    rw [show 1 - (Real.exp 1)⁻¹ * a = (Real.exp 1 - a) / Real.exp 1 by field_simp]
    rw [div_div_eq_mul_div, inv_mul_cancel₀ (Real.exp_pos _).ne']
  exact aux _

private theorem pressure (m : ℕ) (hm : 0 < m)
    (ih : ∀ l < m, 0 < l →
      (l:ℝ)/(l+1) ≤ passage 1 l (Real.exp 1)⁻¹ ∧
      passage 1 l (Real.exp 1)⁻¹ ≤ ((l:ℝ)+1)/(l+2)) :
    1+1/((m:ℝ)+1) ≤ Real.exp 1 - cost m ∧
    Real.exp 1 - cost m ≤ 1+1/(m:ℝ) := by
  have cmp : average m 0 ≤ cost m ∧ cost m ≤ average m 1 := by
    have term (i : ℕ) (hi : i ∈ range m) (j : ℕ) (hj : j ∈ range i) :
        0 ≤ ((m:ℝ)-j-1+0)/((m:ℝ)-j+0) ∧
        ((m:ℝ)-j-1+0)/((m:ℝ)-j+0) ≤ passage 1 (m-j-1) (Real.exp 1)⁻¹ ∧
        passage 1 (m-j-1) (Real.exp 1)⁻¹ ≤ ((m:ℝ)-j-1+1)/((m:ℝ)-j+1) := by
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have ht := ih (m-j-1) (by omega) (by omega)
      have hcast : ((m-j-1:ℕ):ℝ) = (m:ℝ)-j-1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m-j), Nat.cast_sub (by omega : j ≤ m), Nat.cast_one]
      have hr : (j:ℝ) + 1 ≤ m := by exact_mod_cast (show j+1 ≤ m by omega)
      rw [hcast, sub_add_cancel, show (m:ℝ)-j-1+2 = m-j+1 by ring] at ht
      simp only [add_zero, sub_add_cancel]
      exact ⟨div_nonneg (by linarith) (by linarith), ht⟩
    unfold average cost
    constructor
    · apply sum_le_sum
      intro i hi
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← line m hm 0 le_rfl i (mem_range.mp hi)]
      exact prod_le_prod₀ (fun j hj => (term i hi j hj).1) (fun j hj => (term i hi j hj).2.1)
    · apply sum_le_sum
      intro i hi
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← line m hm 1 zero_le_one i (mem_range.mp hi)]
      exact prod_le_prod₀ (fun j hj => (term i hi j hj).1.trans (term i hi j hj).2.1)
        (fun j hj => (term i hi j hj).2.2)
  rw [mean m hm 0 le_rfl, mean m hm 1 zero_le_one, add_zero] at cmp
  have h := tail m hm
  constructor <;> linarith

private theorem barriers (m : ℕ) (hm : 0 < m) :
    (m:ℝ)/(m+1) ≤ passage 1 m (Real.exp 1)⁻¹ ∧
    passage 1 m (Real.exp 1)⁻¹ ≤ ((m:ℝ)+1)/(m+2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have h := pressure m hm ih
    have hp : 0 < (m:ℝ) := by positivity
    have step : passage 1 m (Real.exp 1)⁻¹ = 1 / (Real.exp 1 - cost m) := by
      cases m with
      | zero => omega
      | succ n => exact pay n
    rw [step]
    have low := one_div_le_one_div_of_le ((by positivity : (0:ℝ) < 1+1/((m:ℝ)+1)).trans_le h.1) h.2
    have up := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 1+1/((m:ℝ)+1)) h.1
    rw [show (1:ℝ)/(1+1/m) = (m:ℝ)/(m+1) by field_simp] at low
    rw [show (1:ℝ)/(1+1/((m:ℝ)+1)) = ((m:ℝ)+1)/(m+2) by field_simp; ring] at up
    exact ⟨low,up⟩

/-- The Taylor fraction at the critical point has error asymptotic to e divided by depth.
See `thm:sharp`. -/
theorem sharp (n : ℕ) :
    Real.exp 1 / (n+3:ℝ) ≤ Real.exp 1 * (1-passage 1 (n+1) (Real.exp 1)⁻¹) ∧
    Real.exp 1 * (1-passage 1 (n+1) (Real.exp 1)⁻¹) ≤ Real.exp 1 / (n+2:ℝ) := by
  have b := barriers (n+1) (by omega)
  push_cast at b
  obtain ⟨lo,hi⟩ := b
  have a : 1/((n:ℝ)+3) ≤ 1-passage 1 (n+1) (Real.exp 1)⁻¹ := by
    refine le_trans ?_ (sub_le_sub_left hi 1)
    field_simp
    linarith
  have c : 1-passage 1 (n+1) (Real.exp 1)⁻¹ ≤ 1/((n:ℝ)+2) := by
    refine le_trans (sub_le_sub_left lo 1) ?_
    field_simp
    linarith
  constructor
  · simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left a (Real.exp_pos 1).le
  · simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left c (Real.exp_pos 1).le

end ExcessFraction
