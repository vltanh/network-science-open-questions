module

public import Excess.Bounds

@[expose] public section
open Finset Filter Set Topology
open scoped Classical
noncomputable section

namespace Excess



/-- The Airy logarithmic derivative bounds imply a positive mixed derivative. See `lem:mixed`. -/
theorem mixed (t u q v : ℝ) (ht : 0 < t) (hq : 0 < q)
    (he : v = q^2 - (t+u^2/4)) (hv : 0 < v) (hu : 2*q*v < 1) :
    0 < 1/2 - u*v/2 := by
  have h : u < 2*q := by
    by_contra! hu'
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u+2*q by linarith)]
  linarith [mul_lt_mul_of_pos_right h hv]

theorem densityRise {T f : ℕ → ℝ → ℝ} (hd : Density T f) (i : ℕ) :
    StrictMono (T (i+1)) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hd.derivative i x).deriv]
  exact hd.pos i x

private theorem middle {T f : ℕ → ℝ → ℝ} (hd : Density T f) (i : ℕ)
    {x y : ℝ} (h : x < y) :
    ∃ c ∈ Set.Ioo x y, rate T i x y = f (i+1) c / f 3 c := by
  have hc (j : ℕ) : Continuous (T (j+1)) := continuous_iff_continuousAt.mpr fun z =>
    (hd.derivative j z).continuousAt
  obtain ⟨c,hc',he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (T (i+1)) (f (i+1)) h (hc i).continuousOn (fun z _ => hd.derivative i z)
    (T 3) (f 3) (hc 2).continuousOn (fun z _ => hd.derivative 2 z)
  refine ⟨c, hc', ?_⟩
  unfold rate
  rw [div_eq_div_iff (sub_pos.mpr (densityRise hd 2 h)).ne' (hd.pos 2 c).ne']
  linarith

/-- Densities in strict likelihood ratio order give ordered adjacent secants. See `lem:slope`. -/
theorem slopeOrder (T f : ℕ → ℝ → ℝ) (hd : Density T f)
    (x y z : ℝ) (ha : x < y) (hb : y < z) (i : ℕ) :
    (i < 2 → rate T i y z < rate T i x y) ∧
    (i = 2 → rate T i y z = rate T i x y) ∧
    (2 < i → rate T i x y < rate T i y z) := by
  obtain ⟨s,hs,es⟩ := middle hd i ha
  obtain ⟨t,ht,et⟩ := middle hd i hb
  have hst := hs.2.trans ht.1
  rw [es,et]
  refine ⟨fun h => ?_, fun h => ?_, fun h => hd.ratios 2 i h hst⟩
  · have he : f 3 s / f (i+1) s < f 3 t / f (i+1) t := hd.ratios i 2 h hst
    have hi := (inv_lt_inv₀ (div_pos (hd.pos 2 t) (hd.pos i t))
      (div_pos (hd.pos 2 s) (hd.pos i s))).mpr he
    simpa only [inv_div] using hi
  · subst i
    simp [show f 3 t ≠ 0 from (hd.pos 2 t).ne', show f 3 s ≠ 0 from (hd.pos 2 s).ne']

end Excess
