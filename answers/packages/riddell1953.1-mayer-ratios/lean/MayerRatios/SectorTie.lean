module

public import MayerRatios.SectorTieRoots
public import MayerRatios.SectorTieStrip

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

/-- A sector where any root with small imaginary part and positive real part is simple
and has no other root to its right or on the same vertical line. -/
theorem sectorLeader {τ : Measure ℝ} (ht : Thresholds 1 τ) (hv : Concentrated τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ z s : ℂ, |z.im| < η*z.re → 0 < s.re → |s.im| < η →
      s = z * kernel τ s →
      deriv (fun u => u - z * kernel τ u) s ≠ 0 ∧
        ∀ t : ℂ, t = z * kernel τ t → t ≠ s → t.re < s.re := by
  obtain ⟨C,hC⟩ := hv
  let A := max 0 C
  have hA : 0 ≤ A := le_max_left _ _
  obtain ⟨η,hη,hη',hsmall⟩ := Tie.small_angle hA
  refine ⟨η,hη,fun z s hz hx hy hs => ?_⟩
  have hz' : 0 < z.re := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hz) hη.le
  have hw : |z.im| ≤ z.re :=
    hz.le.trans (mul_le_of_le_one_left hz'.le (by linarith only [hη']))
  have hi := (hy.trans hη').le
  constructor
  · rw [(Tie.derivative ht z s).deriv]
    exact fun he => (Tie.slope ht hw hi).ne' (congrArg Complex.re he)
  intro t hu hne
  by_contra! hr
  obtain ⟨b,hb⟩ := hC s.re hx.le
  have hb' : ∃ b, (1+s.re^2)*Tie.moment τ s.re b ≤ A*Tie.base τ s.re :=
    ⟨b,hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Tie.base_pos ht _).le)⟩
  obtain ⟨hc,hd⟩ := hsmall s.im hy
  have hk := (Tie.compare ht hA hb' (by linarith only [hi]) hc hs hu hx hr).trans_lt hd
  have hv' : |t.im| ≤ 1/4 := by simpa using sq_le_sq.mp hk.le
  exact hne (Tie.unique ht hw hi hv' hs hu)

end
end MayerRatios.Sector
