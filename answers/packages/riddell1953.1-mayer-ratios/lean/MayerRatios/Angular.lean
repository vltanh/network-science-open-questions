module

public import MayerRatios.AngularBound
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

namespace MayerRatios

open Filter Topology Finset
open scoped Classical
noncomputable section

namespace Angular

private lemma analytic {t c B q : ℝ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ}
    (ht : 0 < t) (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 < q)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ n, HasSum (term t a n) (v n))
    (cap : ∀ n, v n ≤ 1) (hr : ∀ n, rare t c a n ≤ B * q^n)
    (z : ℂ) (hqz : q * ‖z‖ < 1)
    (hs : ∃ α : ℝ, 0 < α ∧ ‖z‖ < Real.exp (α*c) ∧
      ‖1 + t*z‖ < (1+t)*Real.exp (-α)) :
    DifferentiableAt ℂ (fun w => ∑' i, block t a i w) z := by
  obtain ⟨α,hα,hz,hw⟩ := hs
  obtain ⟨b,hb,hb',hz',hw'⟩ := shrink hz hw
  obtain ⟨r,hrz,hrq⟩ := exists_between ((lt_div_iff₀' hq).mpr hqz)
  let U := {w : ℂ | ‖w‖ < r} ∩ ({w : ℂ | ‖w‖ < b * Real.exp (α*c)} ∩
    {w : ℂ | ‖1 + t*w‖ < (1+t*b)*Real.exp (-α)})
  have hU : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const))
  have hzU : z ∈ U := ⟨hrz,hz',hw'⟩
  have hm := (major_sum ht ha hv cap hb.le hb').add
    (slice_sum ht hc hB hq ha hv hr ((norm_nonneg z).trans hrz.le) ((lt_div_iff₀' hq).mp hrq))
  have hd (i : ℕ × ℕ) : Differentiable ℂ (block t a i) := by
    unfold block
    fun_prop
  have hu := Complex.differentiableOn_tsum_of_summable_norm (F := block t a) hm
    (fun i => (hd i).differentiableOn) hU
    (fun i _ h => bound ht ha hα hb h.1 h.2.1 h.2.2 i)
  exact hu.differentiableAt (hU.mem_nhds hzU)

end Angular

/-- Continuation of the normalized rooted series given a positive mixture and its exceptional tail. -/
theorem binomialContinuation {t c B q : ℝ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ}
    (ht : 0 < t) (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 < q) (hq' : q < 1)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ n, HasSum (term t a n) (v n))
    (cap : ∀ n, v n ≤ 1) (hr : ∀ n, rare t c a n ≤ B * q^n) :
    ∃ F : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => (v n : ℂ) * z^n) (F z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → DifferentiableAt ℂ F z) ∧
      ∀ z : ℂ, q * ‖z‖ < 1 →
        (∃ α : ℝ, 0 < α ∧ ‖z‖ < Real.exp (α*c) ∧
          ‖1 + t*z‖ < (1+t)*Real.exp (-α)) → DifferentiableAt ℂ F z := by
  have h := Angular.analytic ht hc hB hq ha hv cap hr
  refine ⟨fun z => ∑' i, Angular.block t a i z,Angular.identity ht ha hv cap,?_,h⟩
  intro z hz hn
  exact h z ((mul_le_of_le_one_right hq.le hz).trans_lt hq') (Angular.enter ht hc hz hn)

end
end MayerRatios
