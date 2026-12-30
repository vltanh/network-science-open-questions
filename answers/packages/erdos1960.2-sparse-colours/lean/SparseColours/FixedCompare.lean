module

public import SparseColours.FixedMinimum
public import SparseColours.BoundedExponential

/-! From the deterministic loss and the enumeration of marked graphs
to the leading term of a failure probability. -/

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

open Occ

variable {n m a u q : ℕ} [NeZero q]

lemma compare_failure (hm : m ≤ n.choose 2)
    (hmark : ∀ ω : Fresh (Fin n) m,
      |copies q u a ω - (1 - feasible q (u-1) (edgeBag ω))| +
        exceptional q u a (edgeBag ω) ≤ largeMarks q a (edgeBag ω))
    (havg : avg (fun ω : Fresh (Fin n) m => copies q u a ω) = firstMoment q u a n m) :
    |firstMoment q u a n m - failureProb (Fin n) q (u-1) m| +
      avg (fun ω : Fresh (Fin n) m => exceptional q u a (edgeBag ω)) ≤
      avg (fun ω : Fresh (Fin n) m => largeMarks q a (edgeBag ω)) := by
  rw [← havg,failure_avg _ _ hm,← avg_sub]
  refine (add_le_add_left (Shift.mean_abs _) _).trans ?_
  rw [← avg_add]
  exact avg_le hmark

lemma normalize {p f d b B C : ℝ} (hn : 0 < n) (hc : 0 < C) (hb : 0 ≤ b)
    (h₁ : |f - p| + b ≤ B / (n:ℝ)^(a+1)) (h₂ : |(n:ℝ)^a * f - d| ≤ C/n) :
    |(n:ℝ)^a * p - d| ≤ (B+C)/n ∧ b ≤ (B+C)/(n:ℝ)^(a+1) := by
  have h : |(n:ℝ)^a * p - (n:ℝ)^a * f| ≤ B/n := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^a),abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hb).trans h₁)
      (by positivity : 0 ≤ (n:ℝ)^a)).trans_eq ?_
    rw [pow_succ]
    field_simp
  have hh := abs_sub_le ((n:ℝ)^a*p) ((n:ℝ)^a*f) d
  rw [add_div]
  exact ⟨hh.trans (add_le_add h h₂),((le_add_of_nonneg_left (abs_nonneg _)).trans h₁).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hc.le) (by positivity))⟩

end SparseColours.Fixed
