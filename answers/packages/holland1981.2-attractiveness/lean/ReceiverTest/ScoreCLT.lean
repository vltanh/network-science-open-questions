module

public import ReceiverTest.ScoreExperiment
public import ReceiverTest.ScoreExchange

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace Score

def rate (L C t : ℝ) :=
  2 * |t| * Real.sqrt (3*L) + 64 * |t|^3 * errorConstant L * Real.sqrt C

lemma errorConstant_pos {L : ℝ} (hL : 0 < L) : 0 < errorConstant L := by
  unfold errorConstant backgroundConstant
  positivity

lemma rescale {k n L d C : ℝ} (hn : 0 < n) (hkn : k ≤ n) (hL : 0 < L)
    (hd : 0 < d) (hC : 0 < C) (hdC : d ≤ C*n) (t : ℝ) :
    2 * |t/Real.sqrt n| * Real.sqrt (3*L*k/d) +
      8 * |2*(t/Real.sqrt n)|^3 * errorConstant L * k ≤ rate L C t / Real.sqrt d := by
  have he := errorConstant_pos hL
  have hnp := Real.sqrt_pos.mpr hn
  have hdp := Real.sqrt_pos.mpr hd
  have hcn := Real.sqrt_le_sqrt hdC
  rw [Real.sqrt_mul hC.le] at hcn
  unfold rate
  rw [add_div]
  apply add_le_add
  · calc
      _ ≤ 2 * |t/Real.sqrt n| * Real.sqrt (3*L*n/d) := by gcongr
      _ = _ := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), abs_div,
          abs_of_pos hnp]
        field_simp
  · calc
      _ ≤ 8 * |2*(t/Real.sqrt n)|^3 * errorConstant L * n := by gcongr
      _ = 64 * |t|^3 * errorConstant L / Real.sqrt n := by
        rw [abs_mul, abs_div, abs_of_pos hnp, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        nth_rw 2 [← Real.sq_sqrt hn.le]
        field_simp
        ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ hnp hdp, mul_assoc (64 * |t|^3 * errorConstant L)]
        exact mul_le_mul_of_nonneg_left hcn (by positivity)

lemma finite_comparison {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    (hl : graphNull x b P) {n : ℕ} {c C q : ℝ} (hr : regular (x n) (b n) c C q)
    (hn : 4 ≤ n) (hd : 1 ≤ n*q) (t : ℝ) :
    ‖charFun ((P n).map (fun ω => (quadraticScore (x n) (b n) ω.1 - n)/Real.sqrt n)) t -
      charFun ((chiLaw (n-1)).map (fun y => (y-n)/Real.sqrt n)) t‖ ≤
      rate (16*K c C) C t / Real.sqrt (n*q) := by
  obtain ⟨V,ν,X,G,h,hν,hx,hg,he,hg'⟩ := graph_experiment hl hr hn hd
  have hm : Measurable (fun z : Row n => quadraticScore (x n) (b n) z.1) :=
    measurable_of_countable _
  have hx' : Measurable (fun z : Pair n → DrawPair => ‖∑ i, X i (z i)‖^2) :=
    (measurable_total (fun i => (hx i).measurable)).norm.pow_const _
  have hg'' : Measurable (fun z : Pair n → DrawPair => ‖∑ i, G i (z i)‖^2) :=
    (measurable_total (fun i => (hg i).measurable)).norm.pow_const _
  have ha : (P n).map (fun ω => (quadraticScore (x n) (b n) ω.1 - n)/Real.sqrt n) =
      ((P n).map (fun z => quadraticScore (x n) (b n) z.1)).map
        (fun y => (y-n)/Real.sqrt n) := by
    rw [Measure.map_map (by fun_prop) hm]
    rfl
  rw [ha, he, ← hg', char_scaled _ _ _ _ hx', char_scaled _ _ _ _ hg'', ← mul_sub,
    norm_mul, norm_wave, one_mul]
  apply (quadratic_wave_bound h hx hg (t / Real.sqrt n)).trans
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkn : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hdC : (n:ℝ)*q ≤ C*n := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hr.2.2.2.1 hn'.le
  exact rescale hn' hkn h.constant (zero_lt_one.trans_le hd)
    (zero_lt_one.trans_le hr.2.1) hdC t

end Score

/-- At fixed frequency, the centered quadratic receiver score agrees with the
chi-square reference up to order `1/√d` above the logarithmic cutoff. See `lem:score`. -/
theorem scoreCharacteristic (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      ‖charFun ((P n).map (fun ω => (quadraticScore (x n) (b n) ω.1 - n)/Real.sqrt n)) t -
        charFun ((chiLaw (n-1)).map (fun y => (y-n)/Real.sqrt n)) t‖ ≤ C/Real.sqrt (degree x n) := by
  obtain ⟨c,C,hc,hC,h⟩ := hc
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hL : 0 < 16*Score.K c C := by unfold Score.K; positivity
  have he := Score.errorConstant_pos hL
  refine ⟨Score.rate (16*Score.K c C) C t + 1, by unfold Score.rate; positivity, ?_⟩
  have hg : Tendsto (fun n : ℕ => Real.log n ^ 10) atTop atTop :=
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 4, hg.eventually (eventually_ge_atTop 1)] with n hn hm
  intro hd
  have hn' : 0 < n := by omega
  have heq : (n:ℝ)*(degree x n/n) = degree x n :=
    mul_div_cancel₀ _ (by exact_mod_cast hn'.ne')
  have hr : Score.regular (x n) (b n) c C (degree x n/n) := ⟨hc,hC,h n hn'⟩
  have hf := Score.finite_comparison hl hr hn (by rw [heq]; exact hm.trans hd) t
  rw [heq] at hf
  exact hf.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.sqrt_nonneg _))

end ReceiverTest
