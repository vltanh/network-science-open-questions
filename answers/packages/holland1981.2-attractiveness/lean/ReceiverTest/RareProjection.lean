module

public import ReceiverTest.RareEvents
public import ReceiverTest.ProjectedLimits
public import ReceiverTest.SameGraph
public import ReceiverTest.CellCoupling

@[expose] public section

namespace ReceiverTest.Rare

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

open Matching

variable {x : Odds} {b : ℕ → ℝ} {R : CellRows} [∀ n, IsProbabilityMeasure (R n)]
    {k : ℕ → ℕ} {a : ℝ}

attribute [local instance] aggregate_prob

lemma sample_square (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop)
    (hh : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 a)) :
    Tendsto (fun w : Samples k => k w.1 * sampleDegree w.2.1^2) (rows R k) (𝓝 a) := by
  have h := (hh.comp (row_indices R k)).mul ((sample_ratio hc hr hk (degree_small hc hk hh) ht).pow 2)
  rw [one_pow,mul_one] at h
  refine h.congr' ?_
  filter_upwards [(hk.comp (row_indices R k)).eventually (eventually_gt_atTop 0)] with w hw
  have he : 0 < degree x (k w.1) := degree_pos hc hw
  simp only [Function.comp_apply,div_pow]
  field_simp

lemma sample_moment (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop)
    (hh : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 a)) (g : ℝ → ℝ) {m : ℝ}
    (hg : Tendsto (fun d => g d / d^2) (𝓝[>] (0:ℝ)) (𝓝 m)) :
    Tendsto (fun w : Samples k => k w.1 * g (sampleDegree w.2.1)) (rows R k) (𝓝 (a*m)) := by
  have hs := sample_small hc hr hk (degree_small hc hk hh) ht
  refine ((sample_square hc hr hk ht hh).mul (hg.comp hs)).congr' ?_
  filter_upwards [hs.eventually self_mem_nhdsWithin] with w hw
  have he : 0 < sampleDegree w.2.1 := hw
  simp only [Function.comp_apply]
  field_simp

lemma sample_scale (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop)
    (hh : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 a)) :
    Tendsto (fun w : Samples k => Real.sqrt (k w.1) *
      Real.sqrt (projectedVariance (sampleDegree w.2.1))) (rows R k)
        (𝓝 (Real.sqrt (a * (8*(Real.log 2)^2)))) := by
  have h := (sample_moment hc hr hk ht hh _ Projection.projected_small).sqrt
  simpa only [Real.sqrt_mul (Nat.cast_nonneg _)] using h

lemma graph_comp {n : ℕ} {P Q : Measure (Row n)} (he : P.map observed = Q.map observed)
    (F : Digraph n → ℝ) (hF : ∀ w, F (observed w) = F w.1) :
    P.map (fun ω => F ω.1) = Q.map (fun ω => F ω.1) := by
  have hf (μ : Measure (Row n)) : μ.map (fun ω => F ω.1) = (μ.map observed).map F := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    exact congrArg (fun f => μ.map f) (funext fun ω => (hF ω).symm)
  rw [hf P,hf Q,he]

lemma same_plugin {n : ℕ} {P Q : Measure (Row n)} (he : P.map observed = Q.map observed) :
    P.map (fun ω => pluginDiff ω.1) = Q.map (fun ω => pluginDiff ω.1) :=
  graph_comp he _ (by intro w; simp only [pluginDiff,observed_gain,sampleDegree,arcCount,observed_arc])

omit [∀ n, IsProbabilityMeasure (R n)] in
lemma graph_null (hr : cellBounds x b R) : graphNull x b (aggregate R) :=
  fun n => ⟨(hr.1 n).1,(hr.1 n).2.1⟩

end

end ReceiverTest.Rare
