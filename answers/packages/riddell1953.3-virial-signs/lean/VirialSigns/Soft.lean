module

public import VirialSigns.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Spectral tails and the sign transition for an inverse-power bond. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

/-- The multiplicity of each omitted angular eigenspace improves the cubic
tail estimate from the remaining Hilbert-Schmidt mass. -/
theorem spectral_tail {ι : Type*} (a w : ι → ℝ) (m S : ℝ) (hm : 0 < m)
    (hw : ∀ i, m ≤ w i) (hs : HasSum (fun i => w i * a i ^ 2) S) :
    Summable (fun i => w i * a i ^ 3) ∧
    |∑' i, w i * a i ^ 3| ≤ S * Real.sqrt (S/m) := by
  have hn (i : ι) : 0 ≤ w i * a i ^ 2 :=
    mul_nonneg (hm.le.trans (hw i)) (sq_nonneg _)
  have h (i : ι) : ‖w i * a i ^ 3‖ ≤ w i * a i ^ 2 * Real.sqrt (S/m) := by
    have ht := hs.summable.le_tsum i (fun j _ => hn j)
    rw [hs.tsum_eq] at ht
    rw [pow_succ,← mul_assoc,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn i)]
    apply mul_le_mul_of_nonneg_left _ (hn i)
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ hm,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)).trans ht
  have maj := hs.mul_right (Real.sqrt (S/m))
  have absSum := Summable.of_norm_bounded maj.summable h
  refine ⟨absSum, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm absSum.norm).trans
    ((absSum.norm.tsum_le_tsum h maj.summable).trans_eq maj.tsum_eq)

/-- The signed polynomial uses the cycle, diamond and clique integrals.
The hypotheses are the one-sided kernel bounds, including a value at
5.45996 and the slope there and on the intervening range. -/
theorem soft_transition (C D K B s : ℝ → ℝ)
    (he : ∀ k > 3, B k = 6*D k - 3*C k - K k)
    (hk : ∀ k > 3, 0 ≤ K k ∧ K k ≤ D k)
    (hl : ∀ k > 3, k ≤ 4.5 → 6*D k - 3*C k < 0)
    (hu : ∀ k, 6.75 ≤ k → 0 < 5*D k - 3*C k)
    (hc : ContinuousOn B (Set.Icc 4.5 6.75))
    (hd : ∀ k ∈ Set.Ioo (4.5 : ℝ) 6.75, HasDerivAt B (s k) k)
    (hs : ∀ k ∈ Set.Ioo (4.5 : ℝ) 6.75, 0 < s k)
    (ht : ∀ k ∈ Set.Ioo (5.45995 : ℝ) 5.45996, 1/4 < s k)
    (hp : 0 < B 5.45996 ∧ B 5.45996 < 0.0000025) :
    ∃ k₀ ∈ Set.Ioo (5.45995 : ℝ) 5.45996, B k₀ = 0 ∧
      ∀ k > 3, (k < k₀ → B k < 0) ∧ (k₀ < k → 0 < B k) := by
  have hmono : StrictMonoOn B (Set.Icc 4.5 6.75) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    intro k h
    rw [(hd k h).deriv]
    exact hs k h
  have hsub := hc.mono (Set.Icc_subset_Icc
    (by norm_num : (4.5:ℝ) ≤ 5.45995) (by norm_num : (5.45996:ℝ) ≤ 6.75))
  obtain ⟨t,ht₀,hval⟩ := exists_hasDerivAt_eq_slope B s (by norm_num) hsub
    (fun k h => hd k ⟨by linarith only [h.1],by linarith only [h.2]⟩)
  rw [eq_div_iff (by norm_num : (5.45996:ℝ)-5.45995 ≠ 0)] at hval
  have hx : B 5.45995 < 0 := by linarith only [hp.2,ht t ht₀,hval]
  obtain ⟨k₀,hk₀,h₀⟩ := intermediate_value_Ioo (by norm_num) hsub
    (show 0 ∈ Set.Ioo (B 5.45995) (B 5.45996) from ⟨hx,hp.1⟩)
  have hdom : k₀ ∈ Set.Icc (4.5:ℝ) 6.75 :=
    ⟨by linarith only [hk₀.1],by linarith only [hk₀.2]⟩
  refine ⟨k₀,hk₀,h₀,?_⟩
  intro k h
  constructor
  · intro h'
    by_cases hn : k ≤ 4.5
    · linarith only [he k h,(hk k h).1,hl k h hn]
    · exact (hmono ⟨le_of_not_ge hn, h'.le.trans hdom.2⟩ hdom h').trans_eq h₀
  · intro h'
    by_cases hn : 6.75 ≤ k
    · linarith only [he k h,(hk k h).2,hu k hn]
    · exact h₀.symm.trans_lt (hmono hdom ⟨hdom.1.trans h'.le, le_of_not_ge hn⟩ h')

end

end VirialSigns
