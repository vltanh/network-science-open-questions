module

public import SubsetPaths.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SubsetPaths

/-- Mean squared distance gives the congestion bound in `lem:floor`. -/
theorem floorBound {Q E : Type} [Fintype Q] [Fintype E] (path : Q → Finset E)
    (d : Q → ℕ) (B : ℕ) (hd : ∀ q, d q ≤ (path q).card)
    (hu : ∀ e, load path e ≤ B) :
    ∑ q, (d q)^2 ≤ Fintype.card E * B := by
  calc
    _ ≤ ∑ q, (path q).card ^ 2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (hd i) 2
    _ = ∑ e, load path e := by
      unfold load
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter]
      simp [sq]
    _ ≤ _ := by simpa using sum_le_card_nsmul univ (load path) B (fun i _ => hu i)

private theorem vandermonde (k b : ℕ) :
    ∑ j ∈ range (k+1), k.choose j * b.choose j = (k+b).choose k := by
  rw [add_comm k b, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  simp only [Nat.choose_symm (mem_range_succ_iff.mp hj), mul_comm]

/-- First and second moments of the distance shells in `lem:moments`. -/
theorem moments (k b : ℕ) :
    (∑ j ∈ range (k+2), j * shell (k+1) (b+1) j) = (k+1) * (k+b+1).choose (k+1) ∧
    (∑ j ∈ range (k+2), j^2 * shell (k+1) (b+1) j) = (k+1) * (b+1) * (k+b).choose k := by
  constructor
  · rw [sum_range_succ', show k+b+1 = k+(b+1) by omega]
    have h : (∑ j ∈ range (k+1), k.choose j * (b+1).choose (j+1)) =
        (k+(b+1)).choose (k+1) := by
      conv_rhs =>
        rw [add_comm k (b+1), Nat.add_choose_eq,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), mul_zero,
        add_zero, Nat.succ_sub_succ_eq_sub]
      refine sum_congr rfl fun j hj => ?_
      rw [Nat.choose_symm (mem_range_succ_iff.mp hj), mul_comm]
    rw [← h, mul_sum, zero_mul, add_zero]
    refine sum_congr rfl fun j _ => ?_
    unfold shell
    rw [← mul_assoc (k+1), Nat.add_one_mul_choose_eq]
    ring
  · rw [sum_range_succ', ← vandermonde, mul_sum, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero]
    refine sum_congr rfl fun j _ => ?_
    unfold shell
    calc
      _ = ((k+1).choose (j+1) * (j+1)) * ((b+1).choose (j+1) * (j+1)) := by ring
      _ = _ := by rw [← Nat.add_one_mul_choose_eq, ← Nat.add_one_mul_choose_eq]; ring

/-- The histogram switch gives the orientation identity in `lem:orient`. -/
theorem orientations (d : ℕ) (p : ℕ → ℝ) (h1 : p 1 = 0)
    (h2 : p (d+1) = 0) (h3 : p (d+2) = 0)
    (hs : ∀ z ≤ d, p z * (d-(z:ℝ)) * (d-(z:ℝ)-1) = p (z+2) * ((z:ℝ)+2)^2) :
    ∑ z ∈ range (d+1), p z * tally d z = (d:ℝ) * ∑ z ∈ range (d+1), p z := by
  let g (z : ℕ) := p z * (z:ℝ)/2
  have shift : ∑ z ∈ range (d+1), g (z+2) = ∑ z ∈ range (d+1), g z := by
    have h : ∑ z ∈ range (d+1+2), g z = ∑ z ∈ range (d+1), g z := by
      rw [sum_range_succ, sum_range_succ]
      simp only [g, h2, h3, zero_mul, zero_div, add_zero]
    rw [sum_range_succ', sum_range_succ'] at h
    rw [show g 1 = 0 by simp [g, h1], show g 0 = 0 by simp [g], add_zero, add_zero] at h
    exact h
  have one (z : ℕ) (hz : z ∈ range (d+1)) :
      p z * tally d z = (d:ℝ) * p z - g z + g (z+2) := by
    have ht := hs z (mem_range_succ_iff.mp hz)
    unfold tally g
    push_cast
    have hne : (z:ℝ)+2 ≠ 0 := by positivity
    field_simp
    linarith only [ht]
  rw [sum_congr rfl one, sum_add_distrib, sum_sub_distrib, ← mul_sum, shift]
  ring

/-- Pointwise error from a contraction on a finite orbit in `lem:orbit`. -/
theorem orbit {H : Type} [Fintype H] (v : ℕ → H → ℝ) (ρ : ℝ)
    (h0 : ∀ i, |v 0 i| ≤ 1)
    (hc : ∀ j, ∑ i, (v (j+1) i)^2 ≤ ρ^2 * ∑ i, (v j i)^2)
    (j : ℕ) (i : H) : (v j i)^2 ≤ (ρ^2)^j * Fintype.card H := by
  have total (n : ℕ) : ∑ a, (v n a)^2 ≤ (ρ^2)^n * Fintype.card H := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul, show (Fintype.card H : ℝ) = ∑ _ : H, (1:ℝ) by simp]
      refine sum_le_sum fun a _ => ?_
      rw [← sq_abs]
      nlinarith [h0 a, abs_nonneg (v 0 a)]
    | succ n ih =>
      apply (hc n).trans
      rw [pow_succ' (ρ^2) n, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
  exact le_trans (single_le_sum (fun a _ => sq_nonneg (v j a)) (mem_univ i)) (total j)

end SubsetPaths
