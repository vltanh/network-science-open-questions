module

public import MayerRatios.ConcavePass
public import MayerRatios.ConcaveGrid
public import MayerRatios.BarrierPersistence

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {s t z : ℂ}

lemma reflect (κ : Fluid) (s : ℂ) : conj (κ.β s) = κ.β (conj s) := by
  simp only [κ.numerator,F,← integral_conj]
  simp [← Complex.exp_conj]

lemma otherRoot (he : κ.H z s = 0) : κ.H (conj z) (conj s) = 0 := by
  simpa only [Fluid.H,map_sub,map_mul,map_zero,reflect] using
    congrArg (fun u : ℂ => conj u) he

lemma absArg (κ : Fluid) (s : ℂ) :
    ‖κ.β s‖ = ‖F κ.τ (-((s.re:ℂ) + (|s.im|:ℝ)*Complex.I))‖ := by
  rcases le_total 0 s.im with h|h
  · rw [abs_of_nonneg h,Complex.re_add_im,κ.numerator]
  rw [abs_of_nonpos h,show (s.re:ℂ) + ((-s.im:ℝ):ℂ)*Complex.I = conj s by
    simpa using Complex.re_add_im (conj s),← κ.numerator,← reflect]
  simp

lemma compareHeight (hl : IntervalLaw κ.τ) (hs : κ.H z s = 0) (ht : κ.H z t = 0)
    (h : t.re = s.re) (hp : |s.im| < Real.pi) (h₁ : |s.im| ≤ |t.im|) :
    |t.im| = |s.im| := by
  by_cases he : s.im = 0
  · rw [real_no_tie hs ht he h]
  have hg := continuousWave finiteWave κ.law hl s.re _ _ (abs_pos.mpr he) hp h₁
  have hb : ‖κ.β t‖ ≤ ‖κ.β s‖ := by rw [absArg,absArg κ s,h]; exact hg
  have ha : ‖t‖ ≤ ‖s‖ := calc
    _ = _ := (congrArg norm (sub_eq_zero.mp ht)).trans (norm_mul _ _)
    _ ≤ ‖z‖ * ‖κ.β s‖ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖s‖ := ((congrArg norm (sub_eq_zero.mp hs)).trans (norm_mul _ _)).symm
  have hv := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,h] at hv
  exact le_antisymm (by
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs]
    nlinarith) h₁

/-- On the principal strip the two Fourier comparisons exclude any distinct tie. -/
lemma noTie (hl : IntervalLaw κ.τ) (hz : z.im ≠ 0)
    (hs : κ.H z s = 0) (ht : κ.H z t = 0) (h : t.re = s.re)
    (hp : |s.im| < Real.pi) : t = s := by
  have he : |t.im| = |s.im| := by
    rcases le_total |s.im| |t.im| with hv|hv
    · exact compareHeight hl hs ht h hp hv
    exact (compareHeight hl ht hs h.symm (hv.trans_lt hp) hv).symm
  rcases abs_eq_abs.mp he with hi|hi
  · exact Complex.ext h hi
  have hc : t = conj s := Complex.ext h hi
  rw [hc] at ht
  exact (hz (Complex.conj_eq_iff_im.mp
    ((activity_eq (otherRoot hs)).symm.trans (activity_eq ht)))).elim

lemma noCutTie {P : ℂ → ℂ} {r : ℝ} (hl : IntervalLaw κ.τ) (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ P (cut r))
    (he : ∀ z ∈ cut r, κ.H z (P z) = 0)
    (hi : ∀ z : ℂ, 0 < z.im → 0 < (P z).im ∧ (P z).im < Real.pi)
    (hx : ∀ x : ℝ, 0 < x → (P x).im = 0 ∧ 0 < (P x).re)
    (hz : z ∈ cut r) (ht : κ.H z t = 0) (h : t.re = (P z).re) :
    t = P z := by
  have hc := branch_conj hr ha hx hz
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · exact noTie hl hy.ne' (he z hz) ht h
      (by rw [abs_of_pos (hi z hy).1]; exact (hi z hy).2)
  · rw [Complex.conj_eq_iff_im.mpr hy.symm] at hc
    exact real_no_tie (he z hz) ht (Complex.conj_eq_iff_im.mp hc) h
  refine noTie hl hy.ne (he z hz) ht h ?_
  have hv := hi (conj z) (by simpa using hy)
  rw [← hc,Complex.conj_im] at hv
  rw [abs_of_neg (by linarith [hv.1] : (P z).im < 0)]
  exact hv.2

end
end MayerRatios.Concave
