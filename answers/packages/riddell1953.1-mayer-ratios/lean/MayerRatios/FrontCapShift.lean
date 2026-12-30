module

public import MayerRatios.FrontDefs
public import MayerRatios.BarrierTranslate
public import MayerRatios.ZerosLog
public import MayerRatios.ZerosPower
public import MayerRatios.ZerosGas

@[expose] public section

namespace MayerRatios.Front.Cap

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {c : ℕ → ℝ} {a u : ℝ}

def term (c : ℕ → ℝ) (a : ℝ) (n j : ℕ) := |c n| * a^(n-j) * n.choose j

/-- Coefficients after translating the nonnegative series by a real displacement. -/
def shifted (c : ℕ → ℝ) (a : ℝ) (j : ℕ) := ∑' n, term c a n j

lemma term_nonneg (ha : 0 ≤ a) (n j : ℕ) : 0 ≤ term c a n j := by
  unfold term
  positivity

lemma shifted_nonneg (ha : 0 ≤ a) (j : ℕ) : 0 ≤ shifted c a j :=
  tsum_nonneg fun n => term_nonneg ha n j

lemma term_above {n j : ℕ} (h : j ∉ range (n+1)) : term c a n j = 0 := by
  have hj := Nat.choose_eq_zero_of_lt (show n < j from Nat.le_of_not_lt (mt mem_range.mpr h))
  simp [term, hj]

lemma row (c : ℕ → ℝ) (a t : ℝ) (n : ℕ) :
    HasSum (fun j => term c a n j * t^j) (|c n| * (a+t)^n) := by
  have he : |c n| * (a+t)^n = ∑ j ∈ range (n+1), term c a n j * t^j := by
    rw [add_comm a, add_pow, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold term
    ring
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (fun j hj => by rw [term_above hj, zero_mul])

lemma rows_summable (ha : 0 ≤ a) (hu : 0 < u)
    (hs : Summable (fun n => |c n| * (a+u)^n)) :
    Summable (fun p : ℕ × ℕ => term c a p.1 p.2 * u^p.2) := by
  refine (summable_prod_of_nonneg
    (fun p => mul_nonneg (term_nonneg ha _ _) (pow_nonneg hu.le _))).mpr ?_
  exact ⟨fun n => (row c a u n).summable, hs.congr fun n => (row c a u n).tsum_eq.symm⟩

lemma shift_small (ha : 0 ≤ a) (hu : 0 < u)
    (hs : Summable (fun n => |c n| * (a+u)^n)) (j : ℕ) :
    shifted c a j * u^j ≤ ∑' n, |c n| * (a+u)^n := by
  have hm := (rows_summable ha hu hs).prod_symm.prod_factor j
  rw [shifted, ← tsum_mul_right]
  refine hm.tsum_le_tsum (fun n => ?_) hs
  have hr := row c a u n
  exact (hr.summable.le_tsum j (fun k _ =>
    mul_nonneg (term_nonneg ha n k) (pow_nonneg hu.le k))).trans_eq hr.tsum_eq

/-- The translated section is bounded coefficientwise by the full translation. -/
lemma shift_partial (ha : 0 ≤ a) (hu : 0 < u)
    (hs : Summable (fun n => |c n| * (a+u)^n)) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∑ n ∈ range (N+1), |c n| * (a+t)^n ≤
      ∑ j ∈ range (N+1), shifted c a j * t^j := by
  have he (n : ℕ) (hn : n ∈ range (N+1)) :
      |c n| * (a+t)^n = ∑ j ∈ range (N+1), term c a n j * t^j := by
    rw [← (row c a t n).tsum_eq]
    refine tsum_eq_sum fun j hj => ?_
    have hj' : j ∉ range (n+1) := fun hj' => hj
      (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj') (mem_range.mp hn)))
    rw [term_above hj', zero_mul]
  rw [sum_congr rfl he, sum_comm]
  apply sum_le_sum
  intro j _
  have hm : Summable (fun n => term c a n j) :=
    (summable_mul_right_iff (pow_ne_zero j hu.ne')).mp
      ((rows_summable ha hu hs).prod_symm.prod_factor j)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm.sum_le_tsum _ (fun n _ => term_nonneg ha n j))
    (pow_nonneg ht _)

lemma complex_row (c : ℕ → ℝ) (a : ℝ) (w : ℂ) (n : ℕ) :
    ∑' j, (term c a n j:ℂ) * w^j = (|c n|:ℝ)*(a+w)^n := by
  rw [tsum_eq_sum (s := range (n+1)), add_comm (a:ℂ), add_pow, mul_sum]
  · refine sum_congr rfl fun j _ => ?_
    unfold term
    push_cast
    ring
  exact fun j hj => by rw [term_above hj]; simp

lemma shift_sum (ha : 0 ≤ a) (hu : 0 < u)
    (hs : Summable (fun n => |c n| * (a+u)^n)) {w : ℂ} (hw : ‖w‖ ≤ u) :
    HasSum (fun j => (shifted c a j:ℂ) * w^j)
      (∑' n, (|c n|:ℝ)*(a+w)^n) := by
  let F (n j : ℕ) := (term c a n j:ℂ) * w^j
  have hf : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded (rows_summable ha hu hs) fun p => ?_
    change ‖(term c a p.1 p.2:ℂ)*w^p.2‖ ≤ _
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (term_nonneg ha _ _), norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (term_nonneg ha _ _)
  have h₁ (j : ℕ) : (shifted c a j:ℂ) * w^j = ∑' n, F n j := by
    rw [shifted, Complex.ofReal_tsum, ← tsum_mul_right]
  have he := hf.tsum_comm
  change (∑' j, ∑' n, F n j) = ∑' n, ∑' j, (term c a n j : ℂ) * w^j at he
  simp_rw [complex_row] at he
  simp_rw [h₁]
  rw [← he]
  exact hf.prod_symm.prod.hasSum

end
end MayerRatios.Front.Cap
