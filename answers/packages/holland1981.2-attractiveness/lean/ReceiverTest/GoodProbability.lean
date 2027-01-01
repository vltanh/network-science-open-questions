module

public import ReceiverTest.GoodFit

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

namespace Concentration

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C d : ℝ} {μ : Measure (Row n)}

private lemma total_budget (n : ℕ) (hn : 4 ≤ n) (u : ℝ) :
    ((n:ℝ)*cost n + n*cost n + cost n + cost n + cost n) +
      2*(n*(n*cost n) + cost n + u) ≤ 18 / n + 2*u := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le h
  have ht : 0 ≤ cost n := by unfold cost; positivity
  have h₂ : (n:ℝ) ≤ (n:ℝ)^2 := le_self_pow₀ h (by decide)
  have h₁ := h.trans h₂
  calc
    _ ≤ 9 * ((n:ℝ)^2 * cost n) + 2*u := by
      linarith only [mul_le_mul_of_nonneg_right h₂ ht, mul_le_mul_of_nonneg_right h₁ ht]
    _ = _ := by unfold cost; field_simp; ring

lemma Setting.failure [IsProbabilityMeasure μ] (H : Setting x b c C d μ) :
    μ.real {ω | ¬ Good x b ω.1 d (radius n d)} ≤ 18 / n + 2*cubicCost c C n := by
  have hall := ((H.margin_event.add H.mutual_event).add H.weighted_event).add
    (Likely.all H.fit_event)
  rw [Fintype.card_bool, Nat.cast_ofNat] at hall
  have hg : Likely μ (18 / n + 2*cubicCost c C n)
      (fun ω => Good x b ω.1 d (radius n d)) := by
    apply (hall.bound (total_budget n H.size _)).mono
    rintro ω ⟨⟨⟨hm,hp⟩,hw⟩,hf⟩
    refine ⟨hm,hp,hw,?_,fun hh f => hf f hh⟩
    have hq := H.params.2.2.1
    rw [abs_mul, abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left hm.aggregate hq.le).trans H.mean_threshold
  exact hg

lemma budget_zero (c C : ℝ) :
    Tendsto (fun n : ℕ => 18 / (n:ℝ) + 2*cubicCost c C n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have ht : Tendsto (fun n : ℕ => Real.log n ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hl
  have hc : Tendsto (cubicCost c C) atTop (𝓝 0) := ht.const_div_atTop _
  simpa using (hn.const_div_atTop 18).add (hc.const_mul 2)

end Concentration

open Concentration

/-- The margin, mutual-count and quadratic-fit bounds hold with probability tending to one
above the logarithmic degree cutoff. See `lem:probability`. -/
theorem goodProbability (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      (P n).real {ω | ¬ Good (x n) (b n) ω.1 (degree x n) (radius n (degree x n))} < ε := by
  obtain ⟨c,C,hc,hC,h⟩ := hc
  intro ε hε
  have hg := (budget_zero c C).eventually (gt_mem_nhds hε)
  have hl' : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => Real.log n ^ 10) atTop atTop :=
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp hl'
  filter_upwards [hg, eventually_ge_atTop 4,
    hl'.eventually (eventually_ge_atTop (scale c C + 3)),
    ht.eventually (eventually_ge_atTop (scale c C ^ 2))] with n hp hn ha hb
  intro hd
  have H : Setting (x n) (b n) c C (degree x n) (P n) := by
    refine ⟨hn, ⟨hc,hC,h n (by omega)⟩, rfl, hd, ha, hb.trans hd, (hl n).1, ?_⟩
    intro e s
    have he : {ω | observed e ω = s} =
        {ω : Row n | ω.1 e.val.1 e.val.2 = s.1 ∧ ω.1 e.val.2 e.val.1 = s.2} := by
      ext ω
      simp [observed, Score.draw, Prod.ext_iff]
    rw [he]
    exact (hl n).2 _ _ e.property.ne _ _
  exact H.failure.trans_lt hp

end Dense
end ReceiverTest
