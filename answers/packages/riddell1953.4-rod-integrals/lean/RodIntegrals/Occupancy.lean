module

public import RodIntegrals.Cutoff

/-! Concentration for the uniform allocation of words to mesh bins. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


open Real Filter Topology

/-- The generating function for one residue occupancy. -/
theorem load_mgf (n : ℕ) (j : Fin q) (t : ℝ) :
    (∑ b : Bins n q, (1 + t) ^ load b j) = ((q : ℝ) + t) ^ n := by
  let f : Fin n → Fin q → ℝ := fun _ k => 1 + if k = j then t else 0
  have hsingle (i : Fin n) : (∑ k, f i k) = (q : ℝ) + t := by
    simp [f, sum_add_distrib]
  calc
    _ = ∑ b : Bins n q, ∏ i, f i (b i) := by
      refine sum_congr rfl fun b _ => ?_
      calc
        _ = ∏ _i ∈ (univ.filter (fun i => b i = j)), (1 + t) := by simp [load]
        _ = _ := by
          rw [prod_filter]
          refine prod_congr rfl fun i _ => ?_
          by_cases he : b i = j <;> simp [f, he]
    _ = ∏ i : Fin n, ∑ k, f i k := (Fintype.prod_sum f).symm
    _ = _ := by simp [hsingle]

/-- Exponential weighting gives a uniform bound for the overloaded words. -/
theorem overflow_mgf (n q r : ℕ) (hq : 0 < q) (t : ℝ) (ht : 0 ≤ t) :
    overflow n q r ≤ (q : ℝ) * ((1 + t / q) ^ n / (1 + t) ^ r) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hw : 1 ≤ 1 + t := by linarith
  have hbound (b : Bins n q) :
      (if Fits b r then (0 : ℝ) else 1) * (1 + t) ^ r ≤
        ∑ j, (1 + t) ^ load b j := by
    split
    · rw [zero_mul]
      exact sum_nonneg fun _ _ => by positivity
    · rename_i h
      obtain ⟨j, hj⟩ := not_forall.mp h
      rw [one_mul]
      exact (pow_le_pow_right₀ hw (le_of_not_ge hj)).trans
        (single_le_sum (f := fun i => (1 + t) ^ load b i)
          (fun _ _ => by positivity) (mem_univ j))
  have hm := sum_le_sum (s := univ) fun b _ => hbound b
  rw [← sum_mul, sum_comm] at hm
  simp_rw [load_mgf] at hm
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  unfold overflow
  rw [show 1 + t / (q : ℝ) = (q + t) / q by field_simp, div_pow]
  field_simp
  exact hm

private theorem log_ratio {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x / 2 - (1 + x) * log (1 + x / 2) ≤ -(x ^ 2) / 6 := by
  have hp : 0 < 1 + x / 2 := by linarith
  have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp)
    (show 0 ≤ 1 + x by linarith)
  refine (sub_le_sub_left hh (x / 2)).trans ?_
  field_simp
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]

/-- A multiplicative tail bound in the range of relative deviations up to one. -/
theorem overflow_exp (n q r : ℕ) (hq : 0 < q) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hr : (1 + x) * (n / (q : ℝ)) ≤ r) :
    overflow n q r ≤ (q : ℝ) * exp (-(x ^ 2) * n / (6 * q)) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  refine (overflow_mgf n q r hq (x / 2) (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hq'.le
  rw [← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow]
  have hu := log_le_sub_one_of_pos (show 0 < 1 + x / 2 / (q : ℝ) by positivity)
  have hl : 0 ≤ log (1 + x / 2) := log_nonneg (by linarith)
  have ht := mul_le_mul_of_nonneg_left (log_ratio hx hx') (show 0 ≤ n / (q : ℝ) by positivity)
  calc
    _ ≤ n * (1 + x / 2 / (q : ℝ) - 1) -
      ((1 + x) * (n / (q : ℝ))) * log (1 + x / 2) :=
        sub_le_sub (mul_le_mul_of_nonneg_left hu (by positivity))
          (mul_le_mul_of_nonneg_right hr hl)
    _ = n / (q : ℝ) * (x / 2 - (1 + x) * log (1 + x / 2)) := by ring
    _ ≤ _ := ht.trans (le_of_eq (by ring))

/-- A near-mean cutoff with a prescribed relative error of q⁻². -/
theorem uniform_bound (G : SimpleGraph (Fin n)) (o : Fin n) (q r : ℕ)
    (hq : 0 < q) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hr : (1 + x) * (n / (q : ℝ)) ≤ r)
    (hs : 18 * (q : ℝ) * log q ≤ x ^ 2 * n) :
    1 - ((q : ℝ)⁻¹) ^ 2 ≤ approxVolume G o q r / exactVolume G o ∧
      approxVolume G o q r / exactVolume G o ≤ 1 := by
  obtain ⟨hl, hu⟩ := cutoff_bounds G o q r hq
  refine ⟨le_trans (sub_le_sub_left ?_ 1) hl, hu⟩
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  refine (overflow_exp n q r hq x hx hx' hr).trans ?_
  calc
    _ ≤ (q : ℝ) * exp (-(3 * log q)) := by
      apply mul_le_mul_of_nonneg_left _ hq'.le
      rw [exp_le_exp, div_le_iff₀ (by positivity : 0 < 6 * (q : ℝ))]
      linarith
    _ = _ := by
      rw [exp_neg, show (3 : ℝ) * log q = (↑(3 : ℕ) : ℝ) * log q by norm_num,
        exp_natCast_mul, exp_log hq']
      field_simp

end

end RodIntegrals
