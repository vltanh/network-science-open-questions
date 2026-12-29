module

public import ExcursionMax.Weights

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcursionMax



/-- A fixed positive count has a signed binomial remainder. See `lem:alt`. -/
theorem alternating (n k : ℕ) :
    alt (n+1) k = (-1 : ℝ)^k * n.choose k := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    unfold alt at ih ⊢
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- The next binomial moment controls the error in the zero mass. See `thm:trunc`. -/
theorem truncation (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hm : ∀ j : ℕ, Summable fun n : ℕ => p n * (n.choose j : ℝ)) (k : ℕ) :
    |cdfSum p k - p 0| ≤ moment p (k+1) := by
  let f (j n : ℕ) := (-1 : ℝ)^j * (p n * n.choose j)
  have hf : ∀ j ∈ range (k+1), Summable (f j) :=
    fun j _ => (hm j).mul_left _
  have ha (n : ℕ) : (∑ j ∈ range (k+1), f j n) = p n * alt n k := by
    unfold alt
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold f; ring
  have hs : Summable fun n => p n * alt n k := by
    simpa only [ha] using summable_sum hf
  have hid : cdfSum p k = ∑' n : ℕ, p n * alt n k := by
    unfold cdfSum moment
    simp_rw [← ha]
    rw [Summable.tsum_finsetSum hf]
    exact sum_congr rfl fun j _ => ((hm j).tsum_mul_left _).symm
  have hz : Summable fun n : ℕ => if n = 0 then p n else 0 := by
    exact summable_of_ne_finset_zero (s := {0}) fun n hn => ite_eq_right (by simpa using hn)
  rw [hid, ← tsum_ite_eq (0:ℕ) p, ← hs.tsum_sub hz, ← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using (hs.sub hz).abs))
    (Summable.tsum_le_tsum ?_ (by simpa only [Real.norm_eq_abs] using (hs.sub hz).abs) (hm (k+1)))
  intro n
  cases n with
  | zero =>
    have he : alt 0 k = 1 := by
      unfold alt
      rw [sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      · simp
    simp [he]
  | succ n =>
    simp only [Real.norm_eq_abs, Nat.succ_ne_zero, ite_false, sub_zero, alternating,
      abs_mul, abs_of_nonneg (hp _), abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, Nat.choose_succ_succ, Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (by simp) (hp _)

/-- A factorial bound gives absolute inversion at zero. See `thm:inv`. -/
theorem inversion (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hm : ∀ j : ℕ, Summable fun n : ℕ => p n * (n.choose j : ℝ))
    (D B : ℝ) (hb : ∀ j, moment p j ≤ D * (B^j / (j.factorial : ℝ))) :
    HasSum (fun j => (-1 : ℝ)^j * moment p j) (p 0) := by
  have hnn (j : ℕ) : 0 ≤ moment p j :=
    tsum_nonneg fun n => mul_nonneg (hp n) (Nat.cast_nonneg _)
  have hs : Summable (moment p) :=
    Summable.of_nonneg_of_le hnn hb ((Real.summable_pow_div_factorial B).mul_left D)
  rw [hasSum_iff_tendsto_nat_of_summable_norm (by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hs.abs),
    tendsto_iff_norm_sub_tendsto_zero]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun j => moment p (j+1)) ?_
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr hs.tendsto_atTop_zero)
  intro k
  rw [Real.norm_eq_abs]
  exact truncation p hp hm k

end ExcursionMax
