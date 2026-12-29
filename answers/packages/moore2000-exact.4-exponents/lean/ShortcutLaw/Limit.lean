module

public import ShortcutLaw.Gauss

@[expose] public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open scoped Classical
noncomputable section

namespace ShortcutLaw

variable {V : Type}

/-- Tilted Fourier inversion yields the local size asymptotic along a parameter sequence. See `thm:tilted`. -/
theorem tilted (F T : ℕ → ℝ⟦X⟧) (c s I : ℕ → ℝ) (u w : ℕ → ℝ → ℝ)
    (v : ℕ → ℝ) (B a b r : ℝ) (hf : ∀ n, constantCoeff (F n) = 0)
    (h : ∀ n, T n = X * (kernel (F n) (c n) (s n)).subst (T n))
    (he : Estimates u w v B a) (hv : Tendsto v atTop (𝓝 b))
    (hr : 0 < r) (hs : Tendsto s atTop (𝓝 r))
    (hi : ∀ n, 2 * Real.pi * Real.exp (N n * I n) *
        coeff (n+1) ((kernel (F n) (c n) (s n))^(n+1)) = ∫ x, phase u w n x) :
    Tendsto (fun n => N n * Real.sqrt (N n) * Real.exp (N n * I n) * mass (F n) (T n) n)
      atTop (𝓝 (Real.sqrt (Real.pi / (b/2)) / (2 * Real.pi * r))) := by
  have hπ := Real.pi_pos
  have lim := (gaussian u w v B a b he hv).div (hs.const_mul (2 * Real.pi))
    (show 2 * Real.pi * r ≠ 0 by positivity)
  apply lim.congr'
  filter_upwards [hs.eventually (lt_mem_nhds hr)] with n hn
  change 0 < s n at hn
  rw [Pi.div_apply,←hi n,←compound (F n) (T n) (c n) (s n) (hf n) (h n)]
  field_simp

end ShortcutLaw
