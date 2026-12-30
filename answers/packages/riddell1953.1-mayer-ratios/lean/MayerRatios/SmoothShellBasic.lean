module

public import MayerRatios.GapBounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

namespace MayerRatios.Jacobi.Smoothing

open MeasureTheory Real
noncomputable section

def height (i : ℕ) : ℝ := (i:ℝ)+1

def potential (b : ℝ) (i : ℕ) (x : Space 1) : ℝ :=
  height i * (smoothTransition (height i * (9-(x 0)^2)) +
    smoothTransition (height i * ((x 0)^2-b^2)) * smoothTransition (height i * (36-(x 0)^2)))

def interaction (b : ℝ) (i : ℕ) (x : Space 1) := 1 - exp (-potential b i x)

lemma height_pos (i : ℕ) : 0 < height i := by unfold height; positivity

lemma smooth (b : ℝ) (i n : ℕ) : ContDiff ℝ n (potential b i) := by
  unfold potential
  fun_prop

lemma nonneg (b : ℝ) (i : ℕ) (x : Space 1) : 0 ≤ potential b i x :=
  mul_nonneg (height_pos i).le (add_nonneg (smoothTransition.nonneg _)
    (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)))

lemma even (b : ℝ) (i : ℕ) (x : Space 1) : potential b i (-x) = potential b i x := by
  simp only [potential,Pi.neg_apply,neg_sq]

lemma zero_off {b : ℝ} {x : Space 1} (i : ℕ)
    (h : ¬(|x 0| < 3 ∨ b ≤ |x 0| ∧ |x 0| < 6)) : potential b i x = 0 := by
  push Not at h
  have h₁ : 9 ≤ (x 0)^2 := by nlinarith only [h.1,sq_abs (x 0)]
  have hp := (height_pos i).le
  rw [potential,smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp
    (sub_nonpos.mpr h₁))]
  by_cases hb : b ≤ |x 0|
  · have h₂ : 36 ≤ (x 0)^2 := by nlinarith only [h.2 hb,sq_abs (x 0)]
    rw [smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp
      (sub_nonpos.mpr h₂)),mul_zero,add_zero,mul_zero]
  have h₃ : (x 0)^2 ≤ b^2 := sq_le_sq.mpr ((not_le.mp hb).le.trans (le_abs_self b))
  rw [smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp
    (sub_nonpos.mpr h₃)),zero_mul,add_zero,mul_zero]

lemma compact (b : ℝ) (i : ℕ) : HasCompactSupport (potential b i) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := fun _ : Fin 1 => (-6:ℝ)) (b := fun _ => 6)) ?_
  intro x hx
  have h : |x 0| < 6 := by
    by_contra! h₀
    apply hx
    apply zero_off
    rintro (hh|hh) <;> linarith
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  exact ⟨fun j => by fin_cases j; exact hl.le,fun j => by fin_cases j; exact hu.le⟩

lemma dominated (b : ℝ) (i : ℕ) : interaction b i ≤ shell b := by
  intro x
  unfold interaction shell
  split
  · exact sub_le_self _ (exp_pos _).le
  rename_i h
  rw [zero_off i h,neg_zero,exp_zero,sub_self]

lemma at_zero (b : ℝ) (i : ℕ) : 0 < interaction b i 0 := by
  have hp : 0 < potential b i 0 := by
    have h₀ := height_pos i
    refine mul_pos h₀ (add_pos_of_pos_of_nonneg (smoothTransition.pos_of_pos ?_)
      (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)))
    simp [h₀]
  exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))

lemma repulsive (b : ℝ) (i : ℕ) : Repulsive (interaction b i) := by
  have hc : Continuous (interaction b i) :=
    continuous_const.sub (continuous_exp.comp (smooth b i 0).continuous.neg)
  have hk : HasCompactSupport (interaction b i) :=
    (compact b i).comp_left (g := fun u => 1 - exp (-u)) (by simp)
  have hn : 0 ≤ interaction b i := fun x =>
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (nonneg b i x)))
  refine ⟨hc.measurable,hc.integrable_of_hasCompactSupport hk,hn,
    fun x => sub_le_self _ (exp_pos _).le,?_,?_⟩
  · intro x
    rw [interaction,interaction,even]
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk hn (at_zero b i).ne'

end
end MayerRatios.Jacobi.Smoothing
