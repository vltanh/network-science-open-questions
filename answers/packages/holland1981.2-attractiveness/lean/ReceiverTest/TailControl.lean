module

public import ReceiverTest.CountChange

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

variable {n : ℕ}

def rowDeviation (x : Fin n → ℝ) (Y : Matching.Sites n → ℕ) (i : Fin n) :=
  (rowSums Y i : ℝ) - n*x i

def colDeviation (x : Fin n → ℝ) (Y : Matching.Sites n → ℕ) (j : Fin n) :=
  (colSums Y j : ℝ) - ∑ i, x i

def fluctuations (x : Fin n → ℝ) (Y : Matching.Sites n → ℕ) :=
  (∑ i, ((rowDeviation x Y i)^6 + (colDeviation x Y i)^6))/n

def tailControl (x : Fin n → ℝ) (ω : CellRow n) :=
  cellError ω + mutualCount ω.1 + fluctuations x ω.2

lemma fluctuation_nonneg (x : Fin n → ℝ) (Y : Matching.Sites n → ℕ) :
    0 ≤ fluctuations x Y := by
  unfold fluctuations
  positivity

lemma tail_nonneg (x : Fin n → ℝ) (ω : CellRow n) : 0 ≤ tailControl x ω :=
  add_nonneg (add_nonneg (mismatch_nonneg ω) (mutual_nonneg ω.1)) (fluctuation_nonneg x ω.2)

lemma margin_deviation (x : Fin n → ℝ) (Y : Matching.Sites n → ℕ)
    (hn : 0 < n) {r : ℝ} (hr : 1 ≤ r) (h : r^5 = (n:ℝ)) (hf : fluctuations x Y ≤ r)
    (hu : ∀ i, n*x i ≤ r) (hv : ∑ i, x i ≤ r) (i : Fin n) :
    (rowSums Y i : ℝ) ≤ 2*r ∧ (colSums Y i : ℝ) ≤ 2*r := by
  have hp : 0 ≤ r := by linarith
  have h₁ : (rowDeviation x Y i)^6 + (colDeviation x Y i)^6 ≤ r^6 := by
    rw [show r^6 = r*n by rw [← h]; ring]
    exact (single_le_sum (f := fun i => (rowDeviation x Y i)^6 + (colDeviation x Y i)^6)
      (fun _ _ => by positivity) (mem_univ i)).trans ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mp hf)
  have h₂ : rowDeviation x Y i ≤ r :=
    le_of_pow_le_pow_left₀ (by norm_num : (6:ℕ) ≠ 0) hp
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (colDeviation x Y i)^6)).trans h₁)
  have h₃ : colDeviation x Y i ≤ r :=
    le_of_pow_le_pow_left₀ (by norm_num : (6:ℕ) ≠ 0) hp
      ((le_add_of_nonneg_left (by positivity : 0 ≤ (rowDeviation x Y i)^6)).trans h₁)
  unfold rowDeviation at h₂
  unfold colDeviation at h₃
  constructor <;> linarith [hu i]

lemma sparse_deterministic (x : Fin n → ℝ) (ω : CellRow n)
    (hn : 2 ≤ n) {r : ℝ} (hr : 1 ≤ r) (h : r^5 = (n:ℝ))
    (hu : ∀ i, n*x i ≤ r) (hv : ∑ i, x i ≤ r) (hd : 0 < ∑ i, x i)
    (hc : tailControl x ω ≤ r) :
    |receiverGain ω.1 - poissonGain (∑ i, x i) (colSums ω.2)| ≤
      900 * (1+Real.log n) * r^2 := by
  have hn₀ : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : 0 ≤ r := by linarith
  have h₁ := mismatch_nonneg ω
  have h₂ := mutual_nonneg ω.1
  have h₃ := fluctuation_nonneg x ω.2
  unfold tailControl at hc
  have he : cellError ω ≤ r := by linarith
  have hm : mutualCount ω.1 ≤ r := by linarith
  have hΔ := margin_deviation x ω.2 hn₀ hr h (by linarith) hu hv
  have hD := margin_bounds ω he (fun i => (hΔ i).1) (fun i => (hΔ i).2)
  have hrn : r ≤ n := by rw [← h]; exact le_self_pow₀ hr (by norm_num)
  have hx : (∑ i, (columnTotals ω.1 i : ℝ)) ≤ (n:ℝ)^3 := by
    simp only [incoming_nat,sum_incoming]
    exact (arcCount_bound ω.1).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hy : (∑ i, (colSums ω.2 i : ℝ)) ≤ (n:ℝ)^3 := by
    calc
      _ ≤ ∑ _i : Fin n, (n:ℝ)^2 := sum_le_sum fun i _ => (hΔ i).2.trans (by nlinarith)
      _ = _ := by simp; ring
  apply le_trans (abs_sub_le _ (poissonGain (∑ i, x i) (columnTotals ω.1)) _)
  refine le_trans (add_le_add (fixedMutual _ hn₀ _ _ hD hd) (show _ ≤ 14*(1+Real.log n)*r from ?_)) ?_
  · rw [gain_eq hn₀ hd,gain_eq hn₀ hd]
    exact (gain_change _ _ hn₀ hy hx).trans
      (mul_le_mul_of_nonneg_left ((column_error ω).trans he) (by linarith [log_n hn₀]))
  have h₄ : 48*((1+3*r)^2+mutualCount ω.1) + 14*r ≤ 900*r^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h₄ (by linarith [log_n hn₀] : 0 ≤ 1+Real.log n)]

end Margins

end ReceiverTest
