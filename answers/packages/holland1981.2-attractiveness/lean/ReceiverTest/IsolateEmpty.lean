module

public import ReceiverTest.IsolateMatching
public import ReceiverTest.LogSeries

@[expose] public section

namespace ReceiverTest

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

theorem emptyGain {n : ℕ} (A : Digraph n) (h : arcCount A = 0) :
    receiverGain A = 0 := by
  have hb : fullSup A ≤ 0 := csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun w => fitLog_nonpos A w.1 w.2.1 w.2.2)
  have hc : senderSup A ≤ 0 := csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun w => fitLog_nonpos A w.1 0 w.2)
  have hu (i) : out A i = 0 := le_antisymm
    ((single_le_sum (s := univ) (fun j _ => out_nonneg A j) (mem_univ i)).trans h.le)
    (out_nonneg A i)
  have hv (i) : incoming A i = 0 := le_antisymm
    ((single_le_sum (s := univ) (fun j _ => in_nonneg A j) (mem_univ i)).trans
      ((sum_incoming A).trans h).le) (in_nonneg A i)
  have hl : 0 ≤ fullSup A := by simpa [fullValue,f,hu,hv,h] using full_value A
  have ht : 0 ≤ senderSup A := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simpa [fitLog,likelihood,off] using sender_bound A 0 0
    simpa [senderValue,f,hu,h] using sender_value A hn
  change 2*(fullSup A-senderSup A) = 0
  rw [hb.antisymm hl,hc.antisymm ht]
  ring

namespace Isolate

lemma phi_zero : phi 0 = 0 := by
  unfold phi
  rw [← tsum_zero (α := ℝ) (β := ℕ)]
  apply tsum_congr
  rintro (_|k) <;> simp [prob,D]

lemma log_expectation {d : ℝ} (hd : 0 < d) :
    0 ≤ ∑' k : ℕ, prob d k * Real.log (k+1) ∧
    (∑' k : ℕ, prob d k * Real.log (k+1)) ≤ d := by
  have hlog (k : ℕ) : Real.log (k+1) ≤ k := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)+1 by positivity)
  refine ⟨tsum_nonneg fun k => mul_nonneg (prob_nonneg d hd k) (Real.log_nonneg (by simp)),?_⟩
  have h := prob_first d hd
  exact le_trans ((poissonMean d hd).2.2.1.tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_left (hlog k) (prob_nonneg d hd k)) h.summable) h.tsum_eq.le

lemma mean_estimate {k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    0 ≤ n*phi (k/n) + 2*k*Real.log (k/n) ∧
      n*phi (k/n) + 2*k*Real.log (k/n) ≤ 2*k^2/n := by
  have hd := div_pos hk hn
  have he : n*phi (k/n) + 2*k*Real.log (k/n) =
      2*k*(∑' j : ℕ, prob (k/n) j * Real.log (j+1)) := by
    rw [(poissonMean _ hd).2.2.2]
    field_simp
    ring
  rw [he]
  obtain ⟨hl,hu⟩ := log_expectation hd
  exact ⟨mul_nonneg (by positivity) hl,(mul_le_mul_of_nonneg_left hu (by positivity)).trans
    (by rw [← mul_div_assoc]; exact le_of_eq (by ring))⟩

end Isolate

end

end ReceiverTest
