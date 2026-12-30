module

public import MayerRatios.BarrierWeakProfile

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology
open scoped ComplexConjugate

/-- A root in the pressure strip cannot tie a distinct root when the barrier is low. -/
theorem noTie {h : ℝ} (hh : 0 < h) (hw : h ≤ 1) :
    ∀ᶠ p : ℝ in 𝓝[≤] (1:ℝ), ∀ z s t : ℂ, 0 < z.im → H h p z s = 0 → H h p z t = 0 →
      0 < s.im → s.im < Real.pi → 0 < (s * Complex.exp s).im → t.re = s.re → t = s := by
  filter_upwards [Weak.small hh] with p hp
  intro z s t hz hs ht hy hπ hi he
  obtain ⟨hx,hgap⟩ := Weak.strip hy hπ hi
  have hs₁ := Weak.root_profile hs
  have ht₁ := Weak.root_profile ht
  rw [abs_of_pos hy] at hs₁
  rw [he] at ht₁
  have hK : 0 ≤ Weak.scale z s.re :=
    mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  rcases le_or_gt |t.im| Real.pi with hv|hv
  · have hp₀ : 0 ≤ p := by linarith [hp.lower]
    have hq : 0 ≤ Weak.second h p s.re :=
      mul_nonneg (sub_nonneg.mpr hp.upper) (Real.exp_pos _).le
    have heq := Weak.in_strip hh hw hp₀ hq hK ⟨hy.le,hπ.le⟩ ⟨abs_nonneg _,hv⟩ hs₁ ht₁
    have he' : t.im^2 = s.im^2 := by rw [← sq_abs t.im,heq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with hpos|hneg
    · exact Complex.ext he hpos
    have hc : t = conj s := Complex.ext he hneg
    rw [hc] at ht
    exact (Weak.conjugate_impossible hz hs ht hy).elim
  exact (Weak.outside hp hK hx hy hπ hv hgap hs₁ ht₁).elim

end MayerRatios.Barrier
