module

public import LastCycles.ForestLimit

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

open Filter Topology

variable {f : ℝ → ℝ} {k : ℕ} {μ a c x : ℝ}

lemma inverse_power (hk : 0 < k) (hx : 0 < x) (a : ℝ) :
    HasDerivAt (fun y => a / y^k) (-(k:ℝ)*a / x^(k+1)) x := by
  refine ((hasDerivAt_const x a).fun_div (hasDerivAt_pow k x) (by positivity)).congr_deriv ?_
  rw [pow_succ x k,show x^k = x^(k-1)*x by rw [← pow_succ,Nat.sub_add_cancel hk]]
  field_simp
  simp

lemma tail_lower (hk : 0 < k) (hf : Tendsto f atTop (𝓝 μ))
    (hd : ∀ᶠ x in atTop, DifferentiableAt ℝ f x)
    (ha : ∀ᶠ x in atTop, (k:ℝ)*a ≤ x^(k+1)*deriv f x) :
    ∀ᶠ x in atTop, a ≤ x^k * (μ-f x) := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and (hd.and ha))
  have ht := hf.add ((tendsto_pow_atTop (α:=ℝ) hk.ne').const_div_atTop a)
  rw [add_zero] at ht
  filter_upwards [eventually_ge_atTop s] with x hx
  have hp := (hs x hx).1
  rw [mul_comm (x^k),← div_le_iff₀ (by positivity),le_sub_iff_add_le']
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  refine monotone_lower (fun t => f t + a/t^k)
    (fun t => deriv f t + (-(k:ℝ)*a/t^(k+1))) hy ?_
  intro t ht
  obtain ⟨h₁,h₂,h₃⟩ := hs t (hx.trans ht)
  refine ⟨h₂.hasDerivAt.add (inverse_power hk h₁ a),?_⟩
  rw [neg_mul,neg_div,← sub_eq_add_neg,sub_nonneg,div_le_iff₀ (by positivity),mul_comm (deriv f t)]
  exact h₃

lemma tail_integrated (hk : 0 < k) (hf : Tendsto f atTop (𝓝 μ))
    (hd : ∀ᶠ x in atTop, DifferentiableAt ℝ f x)
    (ht : Tendsto (fun x => x^(k+1)*deriv f x) atTop (𝓝 c)) :
    Tendsto (fun x => x^k * (μ-f x)) atTop (𝓝 (c/k)) := by
  rw [tendsto_order]
  have hk' : 0 < (k:ℝ) := by positivity
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    rw [lt_div_iff₀ hk',mul_comm] at hb'
    filter_upwards [tail_lower hk hf hd (ht.eventually (le_mem_nhds hb'))] with x hx
    exact hb.trans_le hx
  intro a ha
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  rw [div_lt_iff₀ hk',mul_comm] at hb
  have hd' : ∀ᶠ x in atTop, DifferentiableAt ℝ (-f) x := hd.mono fun _ h => h.neg
  have ha' : ∀ᶠ x in atTop, (k:ℝ)*(-b) ≤ x^(k+1)*deriv (-f) x := by
    filter_upwards [ht.eventually (ge_mem_nhds hb)] with x hx
    rw [deriv.neg,mul_neg,mul_neg]
    exact neg_le_neg hx
  filter_upwards [tail_lower hk hf.neg hd' ha'] with x hx
  linarith

end LastCycles
