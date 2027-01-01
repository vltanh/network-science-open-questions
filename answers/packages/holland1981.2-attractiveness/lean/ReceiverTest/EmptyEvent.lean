module

public import ReceiverTest.CalibrationPositive
public import ReceiverTest.IsolateEmpty

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace Fitting

variable {x : Odds} {b : ℕ → ℝ} {k : ℕ → ℕ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]

lemma atom_small (F : (n : ℕ) → Digraph n → ℝ) (v : ℕ → ℝ)
    (hv : ∀ n (A : Digraph n), arcCount A = 0 → F n A = v n)
    (hz : Tendsto (fun n => kolmogorov
      (fun t => (P n).real {ω | F n ω.1 ≤ t}) normalCDF) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).real {ω | arcCount ω.1 = 0}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := (tendsto_kol_iff (fun _ => unit_probability _ _) normal_unit).mp hz
  filter_upwards [hh (ε/3) (by positivity)] with n hn
  obtain ⟨δ,hδ,hv',_⟩ := local_sandwich normal_cont (v n) (ε/3) (by positivity)
  let s := {ω : Row n | F n ω.1 ≤ v n-δ}
  let t := {ω : Row n | F n ω.1 ≤ v n}
  let e := {ω : Row n | arcCount ω.1 = 0}
  have hd : Disjoint s e := Set.disjoint_left.mpr fun ω hs he => by
    have ha : F n ω.1 ≤ v n-δ := hs
    linarith only [ha,hv n ω.1 he,hδ]
  have hu : s ∪ e ⊆ t := by
    intro ω hw
    rcases hw with hs|he
    · exact le_trans hs (sub_le_self _ hδ.le)
    · exact (hv n ω.1 he).le
  have h := measureReal_mono (μ := P n) hu
  rw [measureReal_union hd (Set.to_countable _).measurableSet] at h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have h₁ : |(P n).real s - normalCDF (v n-δ)| < ε/3 := hn _
  have h₂ : |(P n).real t - normalCDF (v n)| < ε/3 := hn _
  change (P n).real e < ε
  linarith only [h,(abs_lt.mp h₁).1,(abs_lt.mp h₂).2,(abs_lt.mp hv').1]

lemma empty_probability (hc : comparable x b) (hl : coupled x b P) (n : ℕ) (hn : 0 < n) :
    Real.exp (-(n*degree x n)) ≤
      (P n).real {ω | arcCount ω.1 = 0} + (P n).real {ω | columnTotals ω.1 ≠ ω.2} := by
  let a := (n*degree x n)
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hn) (degree_pos hc hn)
  let S := {ω : Row n | (∑ j, ω.2 j) = 0}
  have hh : (P n).real S = Real.exp (-a) := by
    have hs := (total_law n (degree x n) (degree_pos hc hn)).comp (coupled_counts hl n)
    rw [show (P n).real S = (poissonMeasure a.toNNReal).real {0} from
      hs.measureReal_eq (p := fun v => v = 0) MeasurableSet.of_discrete]
    simp [poissonMeasure_real_singleton,Real.coe_toNNReal _ ha.le]
  rw [← show (P n).real S = Real.exp (-(n*degree x n)) from hh]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hw
  by_cases h : columnTotals ω.1 = ω.2
  · left
    have hv : (∑ j, ω.2 j) = 0 := hw
    have hm : ∑ j, (ω.2 j : ℝ) = 0 := by exact_mod_cast hv
    rw [← h] at hm
    simpa [Margins.incoming_nat,Margins.sum_incoming] using hm
  · exact Or.inr h

lemma total_required (hc : comparable x b) (hl : coupled x b P)
    (he : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → Tendsto (fun i => degree x (k i)) atTop (𝓝 0) →
      Tendsto (fun i => (P (k i)).real {ω | columnTotals ω.1 ≠ ω.2}) atTop (𝓝 0))
    (hv : Tendsto (fun n => (P n).real {ω | arcCount ω.1 = 0}) atTop (𝓝 0)) :
    Tendsto (fun n => n*degree x n) atTop atTop := by
  by_contra h
  obtain ⟨a,_,m,hm,hu⟩ := finite_subseq
    ((eventually_gt_atTop 0).mono fun n hn =>
      mul_nonneg (Nat.cast_nonneg n) (degree_pos hc hn).le) h
  have hd : Tendsto (fun i => degree x (m i)) atTop (𝓝 0) := by
    refine (hu.div_atTop (tendsto_natCast_atTop_atTop.comp hm)).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with i hi
    exact mul_div_cancel_left₀ _ (by positivity : (m i:ℝ) ≠ 0)
  have hi := (hv.comp hm).add (he m hm hd)
  have hh : Real.exp (-a) ≤ 0 + 0 := le_of_tendsto_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hu.neg) hi
    ((hm.eventually_gt_atTop 0).mono fun i hn => empty_probability hc hl _ hn)
  linarith [Real.exp_pos (-a)]

end Fitting
end ReceiverTest
