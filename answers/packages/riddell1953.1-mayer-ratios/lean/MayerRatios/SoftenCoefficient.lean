module

public import MayerRatios.SoftenWeight

@[expose] public section

namespace MayerRatios.Soft

open Finset Filter Topology MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ}

lemma coefficient_continuous (hf : Repulsive f) (n : ℕ) :
    ContinuousOn (fun a : ℝ => rooted (fun x => a * f x) n) (Set.Ioc 0 1) := by
  intro a ha
  unfold ContinuousWithinAt rooted
  simp_rw [tsum_fintype]
  refine Tendsto.div_const (tendsto_finsetSum _ fun t _ => ?_) _
  have h := integral_limit (a := a) hf t
    (nhdsWithin_le_nhds (s := Set.Ioc (0:ℝ) 1)) self_mem_nhdsWithin
  simpa only [Tree.integralWeight,sample,draw_scaled f ha.1] using h

/-- Cayley's labelled tree count divided by the factorial of the nonroot count. -/
def free (n : ℕ) : ℝ := (n+1:ℝ)^n / (n+1).factorial

lemma free_count (n : ℕ) : (∑ _t : Tree (Fin n), (1:ℝ)) / n.factorial = free n := by
  have h := cayley (Fin n)
  rw [tsum_fintype,Fintype.card_fin] at h
  rw [free,← h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

lemma coefficient_zero (hf : Repulsive f) (n : ℕ) :
    Tendsto (fun a : ℝ => rooted (fun x => a * f x) n) (𝓝[>] 0) (𝓝 (free n)) := by
  rw [← free_count]
  unfold rooted
  simp_rw [tsum_fintype]
  refine Tendsto.div_const (tendsto_finsetSum _ fun t _ => ?_) _
  have h := integral_limit hf t nhdsWithin_le_nhds (Ioc_mem_nhdsGT zero_lt_one)
  rwa [zero_integral hf t] at h

lemma free_pos (n : ℕ) : 0 < free n := by unfold free; positivity

lemma free_step (n : ℕ) : free (n+1) / free n =
    (1+1/(n+1:ℝ))^n := by
  unfold free
  rw [Nat.factorial_succ (n+1),Nat.cast_mul,pow_succ]
  push_cast
  rw [show 1 + 1 / (n+1:ℝ) = (n+1+1:ℝ)/(n+1) by field_simp,div_pow]
  field_simp

lemma free_limit : Tendsto (fun n => free (n+1) / free n) atTop (𝓝 (Real.exp 1)) := by
  have h : Tendsto (fun n : ℕ => (1+1/(n+1:ℝ))^(n+1)) atTop (𝓝 (Real.exp 1)) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one]
      using (Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)
  have h₁ : Tendsto (fun n : ℕ => 1 + 1/(n+1:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).const_add 1
  have h₂ := h.div h₁ one_ne_zero
  rw [div_one] at h₂
  refine h₂.congr fun n => ?_
  rw [Pi.div_apply,free_step,pow_succ,mul_div_cancel_right₀ _ (by positivity)]

lemma above_power {q : ℝ} (hq : 0 < q) (he : q < Real.exp 1) : ∃ n, q^n < free n := by
  by_contra! h
  obtain ⟨r,hr₁,hr₂⟩ := exists_between he
  have hr := hq.trans hr₁
  let b := fun n => free n / r^n
  have hsum : Summable b := by
    refine Summable.of_nonneg_of_le (g := b)
      (fun n => div_nonneg (free_pos n).le (pow_pos hr n).le)
      (f := fun n => (q/r)^n) (fun n => ?_)
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hr₁))
    unfold b
    rw [div_pow]
    exact div_le_div_of_nonneg_right (h n) (by positivity)
  refine not_summable_of_ratio_test_tendsto_gt_one ((one_lt_div hr).mpr hr₂) ?_ hsum
  refine (free_limit.div_const r).congr fun n => ?_
  have hb (k : ℕ) : 0 ≤ b k := div_nonneg (free_pos k).le (by positivity)
  rw [Real.norm_of_nonneg (hb _),Real.norm_of_nonneg (hb _)]
  unfold b
  rw [pow_succ]
  have := free_pos n
  field_simp

lemma growth_zero (hd : 0 < d) (hf : Repulsive f) :
    Tendsto (fun a : ℝ => growth (fun x => a * f x)) (𝓝[>] 0) (𝓝 (Real.exp 1)) := by
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hb (Real.exp_pos 1))
    obtain ⟨hbq,hp⟩ := max_lt_iff.mp hq
    obtain ⟨n,hn⟩ := above_power hp hq'
    filter_upwards [he,(coefficient_zero hf n).eventually (eventually_gt_nhds hn)] with a ha hl
    exact hbq.trans (lt_of_pow_lt_pow_left₀ n (Real.exp_pos _).le
      (hl.trans_le ((growthBounds hd (scaled hf ha)).2.2.1 n).2))
  · exact he.mono fun _ ha => ((growthBounds hd (scaled hf ha)).2.1).trans_lt hb

end
end MayerRatios.Soft
