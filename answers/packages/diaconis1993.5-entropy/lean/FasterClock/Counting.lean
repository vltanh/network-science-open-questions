module

public import FasterClock.Maximal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FasterClock



/-- Summing path inequalities under a congestion bound. See `lem:routing`. -/
theorem routing {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → ℝ) (u : κ → ℝ)
    (load : ι → κ → ℝ) (D : ℝ) (hu : ∀ j, 0 ≤ u j)
    (hv : ∀ i, v i ≤ ∑ j, load i j * u j) (hd : ∀ j, (∑ i, load i j) ≤ D) :
    (∑ i, v i) ≤ D * ∑ j, u j := by
  apply (sum_le_sum (s := univ) (fun i _ => hv i)).trans
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hd j) (hu j)

/-- Heat comparison in a joint eigenbasis. See `lem:diagonal`. -/
theorem diagonal {ι : Type} [Fintype ι] (f g z : ι → ℝ) (s : ℝ)
    (hs : 0 ≤ s) (hf : ∀ i, g i ≤ f i) :
    (∑ i, Real.exp (-2*s*f i) * (z i)^2) ≤ ∑ i, Real.exp (-2*s*g i) * (z i)^2 := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hf i) (by linarith))

/-- A logarithmic bound for the multiplicity estimate. See `lem:power`. -/
theorem power (n j : ℝ) (hj : 2 ≤ j) (hn : 2*j ≤ n) :
    Real.log n / n ≤ Real.log (2*j) / (2*j) := by
  have hn' : 0 < n := by linarith
  have hj' : 0 < 2*j := by linarith
  have h₁ : 1 ≤ Real.log (2*j) :=
    (Real.le_log_iff_exp_le hj').mpr (by linarith [Real.exp_one_lt_d9])
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hn' hj')
  rw [Real.log_div hn'.ne' hj'.ne'] at h₂
  have h₃ := (le_div_iff₀ hj').mp (show Real.log n - Real.log (2*j) + 1 ≤ n/(2*j)
    by linarith)
  rw [div_le_div_iff₀ hn' hj']
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h₁)]

/-- Geometric decay of the majorant. See `lem:ratio`. -/
theorem ratio (j : ℕ) (hj : 9 ≤ j) (x y : ℝ) (hx : 0 ≤ x)
    (he : (j+1:ℝ) * y^2 = 2 * (1 + 1/(j:ℝ))^(j-1) * x^2) :
    y ≤ (4/5)*x := by
  have hj' : (9:ℝ) ≤ j := by exact_mod_cast hj
  have hpos : 0 < (j:ℝ) := by linarith
  have hb : (1+1/(j:ℝ))^(j-1) ≤ 3 := by
    calc
      _ ≤ Real.exp (1/(j:ℝ))^(j-1) := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = Real.exp ((↑(j-1) : ℝ)*(1/(j:ℝ))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [← div_eq_mul_one_div, div_le_one hpos]
        exact_mod_cast (Nat.sub_le j 1)
      _ ≤ _ := by linarith [Real.exp_one_lt_d9]
  have h₁ := mul_le_mul_of_nonneg_right hb (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hj' (sq_nonneg y)
  nlinarith [sq_nonneg ((4/5)*x-y)]

/-- Uniform bound on partial sums of the majorant. See `lem:majorant`. -/
theorem majorant (b : ℕ → ℝ) (h : ∀ j, 0 ≤ b j)
    (hp : ∀ j < 9, b j ≤ 1) (h₉ : b 9 ≤ 1/3)
    (ht : ∀ j ≥ 9, b (j+1) ≤ (4/5) * b j) (k : ℕ) :
    (∑ j ∈ range k, b j) ≤ 4 * Real.exp 1 := by
  have small : ∑ j ∈ range 9, b j ≤ 9 := by
    apply le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun j hj => hp j (mem_range.mp hj)))
    norm_num
  by_cases hk : k ≤ 9
  · have h₁ : ∑ j ∈ range k, b j ≤ ∑ j ∈ range 9, b j :=
      sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => h i)
    linarith [Real.exp_one_gt_d9]
  have tail (n : ℕ) : (∑ j ∈ range n, b (9+j)) + 5*b (9+n) ≤ 5*b 9 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      linarith [ht (9+n) (by omega)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
  rw [sum_range_add]
  linarith [tail j, h (9+j), Real.exp_one_gt_d9]

/-- The total variation bound for all positive offsets. See `thm:tv`. -/
theorem tv (d c : ℝ) (hd : 0 ≤ d) (ht : d ≤ 1)
    (hu : 1 ≤ c → d^2 ≤ Real.exp 1 * Real.exp (-c)) :
    d ≤ Real.exp (1/2) * Real.exp (-c/2) := by
  by_cases hc : 1 ≤ c
  · have h : (Real.exp (1/2) * Real.exp (-c/2))^2 = Real.exp 1 * Real.exp (-c) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h' : 0 < Real.exp (1/2) * Real.exp (-c/2) := by positivity
    nlinarith [hu hc]
  · rw [← Real.exp_add]
    apply ht.trans
    exact Real.one_le_exp_iff.mpr (by linarith)

/-- Combining the two variance bounds for a separating event. See `lem:lower`. -/
theorem lower (x y m n d : ℝ) (hm : 0 < m)
    (hx : m^2 * x ≤ n/2) (hy : m^2 * y ≤ n/2)
    (hd : 1-x-y ≤ d) : 1-n/m^2 ≤ d := by
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg m)]

end FasterClock
