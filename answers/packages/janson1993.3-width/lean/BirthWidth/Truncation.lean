module

public import BirthWidth.Factorial

@[expose] public section
open Finset Filter Function Real Topology Matrix
open scoped Classical
noncomputable section

namespace BirthWidth


lemma to_zero (l : ℕ) (hl : 0 < l) : Tendsto (scale l) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)^l)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hl.ne').comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hh := (scaleLimit l).mul hi
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

lemma compare (l : ℕ) (hl : 0 < l) (S : ℕ → ℝ) (P C : ℝ) (hP : Tendsto S atTop (𝓝 P))
    (m : ℕ) (h : ∀ n, m ≤ n → S n - S (n+1) ≤ C * (scale l n - scale l (n+1))) :
    S m - P ≤ C * scale l m := by
  have hh := hP.sub ((to_zero l hl).const_mul C)
  rw [mul_zero, sub_zero] at hh
  have ht : S m - C * scale l m ≤ P := by
    apply ge_of_tendsto hh
    filter_upwards [eventually_ge_atTop m] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      change S m - C * scale l m ≤ S n - C * scale l n at ih
      change S m - C * scale l m ≤ S (n+1) - C * scale l (n+1)
      linarith [h n hn]
  linarith

/-- Summable upper bound under the one-step estimate. See `thm:truncation`. -/
theorem truncate (l : ℕ) (hl : 0 < l) (S : ℕ → ℝ) (P : ℝ) (hP : Tendsto S atTop (𝓝 P))
    (hS : ∀ n, l ≤ n → S n - S (n+1) ≤
      3^(l-1) * ((n-l).factorial : ℝ) / (l.factorial * 6^l * ((n+1).factorial : ℝ))) :
    ∀ n, l ≤ n → S n - P ≤ envelope l * scale l n := by
  intro n hn
  apply compare l hl S P _ hP n
  intro r hr
  have h := hn.trans hr
  rw [scaleDelta l r h]
  apply (hS r h).trans_eq
  unfold envelope
  have hf : 0 < (l.factorial:ℝ) := by positivity
  have hg : 0 < ((r+1).factorial:ℝ) := by positivity
  field_simp

/-- Sharp tail from an asymptotic estimate of successive losses. See `thm:sharp`. -/
theorem sharp (l : ℕ) (hl : 0 < l) (S : ℕ → ℝ) (P C : ℝ) (hP : Tendsto S atTop (𝓝 P))
    (hS : Tendsto (fun n => (S n - S (n+1)) / (scale l n - scale l (n+1))) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (S n - P) * (n : ℝ)^l) atTop (𝓝 C) := by
  have hh : Tendsto (fun n => (S n - P) / scale l n) atTop (𝓝 C) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hS (ε/2) (by positivity))
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop l] with n hmn hln
    have he (r : ℕ) (hr : n ≤ r) :
        (C-ε/2) * (scale l r - scale l (r+1)) < S r - S (r+1) ∧
        S r - S (r+1) < (C+ε/2) * (scale l r - scale l (r+1)) := by
      have ht := hm r (hmn.trans hr)
      rw [Real.dist_eq, abs_lt] at ht
      have hp : 0 < scale l r - scale l (r+1) := by
        rw [scaleDelta l r (hln.trans hr)]
        positivity
      rw [← lt_div_iff₀ hp, ← div_lt_iff₀ hp]
      constructor <;> linarith
    have hu := compare l hl S P (C+ε/2) hP n (fun r hr => (he r hr).2.le)
    have hd := compare l hl (fun i => -S i) (-P) (-(C-ε/2)) hP.neg n (fun r hr => by
      linarith [(he r hr).1])
    have hp : 0 < scale l n := by unfold scale; positivity
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith
  have hf := hh.mul (scaleLimit l)
  rw [mul_one] at hf
  refine hf.congr fun n => ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (show scale l n ≠ 0 by unfold scale; positivity)]

end BirthWidth
