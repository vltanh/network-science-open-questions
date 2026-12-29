module

public import SpinLimits.Slopes

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace SpinLimits



private lemma powerStep (V : ℝ → ℝ) (p C : ℝ)
    (h : ∀ t : ℝ, 0 < t → V t = C*t^p) (t : ℝ) (ht : 0 < t) :
    HasDerivAt V (C*p*t^(p-1)) t := by
  have he : V =ᶠ[𝓝 t] (fun x : ℝ => C*x^p) :=
    (lt_mem_nhds ht).mono (fun x hx => h x hx)
  rw [mul_assoc]
  exact ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := p)).const_mul C).congr_of_eventuallyEq he

/-- The derivative obstructions preclude every power law on the positive half-line. See `lem:power`. -/
theorem notPower (V : ℝ → ℝ) (p C : ℝ) (h : Obstruction V) :
    ¬ ∀ t : ℝ, 0 < t → V t = C*t^p := by
  intro he
  have h₁ (t : ℝ) (ht : 0 < t) : deriv V t = C*p*t^(p-1) :=
    (powerStep V p C he t ht).deriv
  rcases h with hd|hr
  · exact cylinders _ hd (powerStep _ _ _ h₁ 1 one_pos).differentiableAt
  have h₂ (t : ℝ) (ht : 0 < t) : deriv (deriv V) t = (C*p)*(p-1)*t^(p-1-1) :=
    (powerStep _ _ _ h₁ t ht).deriv
  exact kink _ hr (powerStep _ _ _ h₂ 1 one_pos).differentiableAt

/-- The normalized variance differs between phases. See `lem:oscillation`. -/
theorem oscillation (V : ℝ → ℝ) (p : ℝ) (h : Obstruction V) :
    ∃ t : ℝ, 0 < t ∧ V t / t^p ≠ V 1 := by
  by_contra! he
  apply notPower V p (V 1) h
  intro t ht
  exact (div_eq_iff (Real.rpow_pos_of_pos ht p).ne').mp (he t ht)

/-- Phase limits with a derivative obstruction exclude convergence of the whole sequence. See `thm:divergent`. -/
theorem divergent (V : ℝ → ℝ) (p : ℝ) (h : Obstruction V)
    (u : ℕ → ℝ)
    (hu : ∀ t : ℝ, 0 < t → ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n => u (k n)) atTop (𝓝 (V t / t^p))) :
    ¬ ∃ c : ℝ, Tendsto u atTop (𝓝 c) := by
  rintro ⟨c,hc⟩
  have he (t : ℝ) (ht : 0 < t) : V t / t^p = c := by
    obtain ⟨k,hk,hw⟩ := hu t ht
    exact tendsto_nhds_unique hw (hc.comp hk)
  obtain ⟨t,ht,hne⟩ := oscillation V p h
  have h₁ := he 1 one_pos
  rw [Real.one_rpow, div_one] at h₁
  exact hne ((he t ht).trans h₁.symm)

end SpinLimits
