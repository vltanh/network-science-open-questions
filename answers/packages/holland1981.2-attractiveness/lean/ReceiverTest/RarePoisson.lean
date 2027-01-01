module

public import ReceiverTest.RareTransfer
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace ReceiverTest.Rare

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

lemma poisson_phase {d : ℝ} (hd : 0 ≤ d) (f : ℕ → ℝ) (t : ℝ) :
    charFun ((poissonMeasure d.toNNReal).map f) t =
      ∑' j : ℕ, (prob d j:ℂ) * phase t (f j) := by
  rw [phase_map,integral_poissonMeasure,Real.coe_toNNReal _ hd]
  simp only [Complex.real_smul,prob]

lemma poisson_limit {a : ℝ} {d : ℕ → ℝ} (ha : 0 ≤ a)
    (hd : ∀ᶠ i in atTop, 0 ≤ d i) (ht : Tendsto d atTop (𝓝 a))
    (f : ℕ → ℝ) (t : ℝ) :
    Tendsto (fun i => charFun ((poissonMeasure (d i).toNNReal).map f) t)
      atTop (𝓝 (charFun ((poissonMeasure a.toNNReal).map f) t)) := by
  let g := fun x j => (prob x j:ℂ)*phase t (f j)
  have hs := (NormedSpace.expSeries_div_hasSum_exp (a+1)).summable
  have hc (j) : Tendsto (fun i => g (d i) j) atTop (𝓝 (g a j)) := by
    have h : Continuous (fun x => g x j) := by unfold g prob;fun_prop
    exact (h.tendsto a).comp ht
  have hb : ∀ᶠ i in atTop, ∀ j : ℕ, ‖g (d i) j‖ ≤ (a+1)^j / j.factorial := by
    filter_upwards [hd,ht.eventually (gt_mem_nhds (by linarith : a < a+1))] with i hi hu
    intro j
    unfold g
    rw [norm_mul,phase_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,prob,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (mul_le_of_le_one_left (by positivity) ?_).trans (pow_le_pow_left₀ hi hu.le j)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hi)
  rw [poisson_phase ha]
  have h := tendsto_tsum_of_dominated_convergence (f := fun i => g (d i)) (g := g a) hs hc hb
  refine h.congr' ?_
  filter_upwards [hd] with i hi
  exact (poisson_phase hi f t).symm

open Matching

variable {x : Odds} {b : ℕ → ℝ} {R : CellRows} [∀ n, IsProbabilityMeasure (R n)]
    {k : ℕ → ℕ} {a : ℝ}

attribute [local instance] aggregate_prob

lemma total_small (hk : Tendsto k atTop atTop)
    (h : Tendsto (fun i => k i * degree x (k i)) atTop (𝓝 a)) :
    Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 0) := by
  have hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0) := by
    refine (h.div_atTop (tendsto_natCast_atTop_atTop.comp hk)).congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
    exact mul_div_cancel_left₀ _ (ne_of_gt (Nat.cast_pos.mpr hi))
  simpa only [mul_zero,mul_assoc,← sq] using h.mul hd

def errorBound (t : ℝ) := 4*t*(t+1)+2*t^2+2

lemma error_pos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ errorBound t := by
  unfold errorBound
  positivity

lemma error_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℕ} {d : ℝ} (hd : 0 < d)
    (hl : HasLaw X (poissonMeasure d.toNNReal) P) :
    Integrable (fun ω => errorBound (X ω)) P ∧
      (∫ ω, errorBound (X ω) ∂P) = 6*d^2+10*d+2 := by
  have h₁ := falling_moment hd hl 1
  have h₂ := falling_moment hd hl 2
  have he (j : ℕ) : errorBound j =
      6*(j.descFactorial 2:ℝ) + 10*(j.descFactorial 1:ℝ) + 2 := by
    rw [errorBound,second_falling]
    simp only [Nat.descFactorial_one]
    ring
  simp only [he]
  refine ⟨((h₂.1.const_mul _).add (h₁.1.const_mul _)).add (integrable_const _),?_⟩
  have hi : Integrable (fun ω => 6*((X ω).descFactorial 2:ℝ) + 10*((X ω).descFactorial 1:ℝ)) P :=
    (h₂.1.const_mul 6).add (h₁.1.const_mul 10)
  rw [integral_add hi (integrable_const _),
    integral_add (h₂.1.const_mul 6) (h₁.1.const_mul 10),integral_const_mul,integral_const_mul,
    h₂.2,h₁.2,integral_const,probReal_univ,one_smul,pow_one]

lemma matching_error (hc : comparable x b) (hr : cellBounds x b R)
    (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop (𝓝 a)) :
    Tendsto (fun w : Samples k => errorBound (total w.2) / k w.1) (rows R k) (𝓝 0) := by
  have hp := hk.eventually (eventually_gt_atTop 0)
  have hs (i) (hi : 0 < k i) := error_mean
    (mul_pos (Nat.cast_pos.mpr hi) (degree_pos hc hi)) (total_distribution hc hr hi)
  have h := (((ht.pow 2).const_mul 6).add (ht.const_mul 10)).add_const 2
  apply small_nonneg (fun i => aggregate R (k i)) (fun i ω => errorBound (total ω) / k i)
  · filter_upwards [hp] with i hi
    exact ⟨(hs i hi).1.div_const _,fun _ => div_nonneg (error_pos (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)⟩
  refine (h.div_atTop (tendsto_natCast_atTop_atTop.comp hk)).congr' ?_
  filter_upwards [hp] with i hi
  rw [integral_div,(hs i hi).2]
  rfl

lemma matching_close (hc : comparable x b) (hr : cellBounds x b R)
    (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop (𝓝 a)) :
    Tendsto (fun w : Samples k => pluginDiff w.2.1 - matchingShift (total w.2))
      (rows R k) (𝓝 0) := by
  have hh := total_small hk ht
  have hb := matching_error hc hr hk ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [matching hc hr hk hh,column_exact hr (degree_small hc hk hh),
    (hk.comp (row_indices R k)).eventually (eventually_gt_atTop 0),
    hb.eventually (gt_mem_nhds one_pos),hb.eventually (gt_mem_nhds hε)] with w hw he hn hu hf
  have hp : 0 < (k w.1:ℝ) := Nat.cast_pos.mpr hn
  have hu' : errorBound (total w.2) < k w.1 := by
    simpa only [one_mul] using (div_lt_iff₀ hp).mp hu
  have hl : 2*((total w.2:ℝ)+1) ≤ k w.1 := by
    unfold errorBound at hu'
    nlinarith [Nat.cast_nonneg (α := ℝ) (total w.2)]
  rw [Real.dist_eq,sub_zero]
  refine (Isolate.matching_estimate ⟨(exact_total he).symm,hw⟩ hl).trans_lt ?_
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by unfold errorBound;linarith) hp.le) hf

omit [∀ n, IsProbabilityMeasure (R n)] in
lemma matching_char (hc : comparable x b) (hr : cellBounds x b R)
    (hk : Tendsto k atTop atTop) (ha : 0 ≤ a)
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop (𝓝 a)) (t : ℝ) :
    Tendsto (fun i => charFun ((aggregate R (k i)).map (fun ω => matchingShift (total ω))) t)
      atTop (𝓝 (charFun ((poissonMeasure a.toNNReal).map matchingShift) t)) := by
  have hp := hk.eventually (eventually_gt_atTop 0)
  have hd : ∀ᶠ i in atTop, 0 ≤ k i * degree x (k i) :=
    hp.mono fun _ hi => mul_nonneg (Nat.cast_nonneg _) (degree_pos hc hi).le
  refine (poisson_limit ha hd ht matchingShift t).congr' ?_
  filter_upwards [hp] with i hi
  rw [← (total_distribution hc hr hi).map_eq,Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _)]
  rfl

lemma graph_transfer {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    (hl : graphNull x b P) (hr : cellBounds x b R) (k : ℕ → ℕ)
    (Y : (i : ℕ) → Row (k i) → ℝ) (ν : ProbabilityMeasure ℝ)
    (hd : Tendsto (fun w : Samples k => pluginDiff w.2.1 - Y w.1 w.2) (rows R k) (𝓝 0))
    (hy : ∀ t : ℝ, Tendsto (fun i => charFun ((aggregate R (k i)).map (Y i)) t)
      atTop (𝓝 (charFun (ν : Measure ℝ) t))) :
    Tendsto (fun i => (⟨(P (k i)).map (fun ω => pluginDiff ω.1),inferInstance⟩ :
      ProbabilityMeasure ℝ)) atTop (@nhds (ProbabilityMeasure ℝ) _ ν) := by
  have h := transfer (fun i => aggregate R (k i)) (fun _ ω => pluginDiff ω.1) Y ν hd hy
  refine h.congr fun i => ?_
  exact Subtype.ext (same_plugin (same_graph (graph_null hr) hl (k i)))

end

end ReceiverTest.Rare
