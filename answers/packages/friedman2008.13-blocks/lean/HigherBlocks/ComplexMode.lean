module

public import HigherBlocks.Bounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HigherBlocks

/-- Bound the modulus of a complex eigenvalue using a real phase of both signs. See `thm:mode`. -/
theorem complexMode {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (hc : below C T) (μ : ℂ) (z : V → ℂ)
    (he : ∀ i, (∑ j, (C i j : ℂ) * z j) = μ * z i)
    (hz : ∃ w : ℂ, ‖w‖ = 1 ∧ 0 < balance p (fun i => (w * z i).re)) :
    ‖μ‖ ≤ (1+β)/2 := by
  by_cases hμ : μ = 0
  · rw [hμ, norm_zero]; linarith
  let x (w : ℂ) (i : V) := (w * z i).re
  let G (w : ℂ) := balance p (x w)
  have hG : Continuous G := by
    have heach (i : V) : Continuous (fun w => x w i) :=
      Complex.continuous_re.comp (continuous_id.mul continuous_const)
    unfold G balance en
    apply Continuous.mul
    · exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (((heach i).max continuous_const).pow 2)
    · exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (((heach i).neg.max continuous_const).pow 2)
  obtain ⟨w, hw, hw'⟩ := hz
  let U := Metric.sphere (0:ℂ) 1
  have hmem (z : ℂ) : z ∈ U ↔ ‖z‖ = 1 := by simp [U]
  have hs : IsCompact U := isCompact_sphere _ _
  obtain ⟨b, hb1, hmax⟩ := hs.exists_isMaxOn ⟨w, (hmem w).mpr hw⟩ hG.continuousOn
  have hy : 0 < balance p (x b) := lt_of_lt_of_le hw' (hmax ((hmem w).mpr hw))
  let a := b * (‖μ‖ : ℂ) / μ
  have ha : a ∈ U := by
    rw [hmem]
    simp [a, Complex.norm_real, (hmem b).mp hb1, hμ]
  apply separation p T C β ‖μ‖ hp hb hu hm hc (norm_nonneg _) (x a) (x b) _ hy (hmax ha)
  intro i
  have h : (∑ j, (C i j : ℂ) * (a * z j)) = (‖μ‖ : ℂ) * (b * z i) := by
    calc
      _ = a * (∑ j, (C i j : ℂ) * z j) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [he]
        unfold a
        field_simp
  have ht := congrArg Complex.re h
  rw [Complex.re_sum] at ht
  simpa only [act, x, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using ht.symm

end HigherBlocks
