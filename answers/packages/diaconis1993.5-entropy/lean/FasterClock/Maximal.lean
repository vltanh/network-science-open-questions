module

public import FasterClock.Geometry

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FasterClock



/-- Terminal costs and integrals admit a common spectral bound. See `thm:maximal`. -/
theorem maximal {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (l c : κ → ℝ) (h k : ι → ℝ → ℝ)
    (H : controlled w l c h k) (a b : ℝ) (ha : 1/2 ≤ a) (hb : a ≤ b) :
    (∑ i, w i * budget (h i) (k i) a b) ≤ Real.exp (-2*a) * ∑ j, c j := by
  obtain ⟨hw,hl,hc,hk,hd,hu,hv⟩ := H
  let F := fun i t => w i * (h i t ^ 2 + k i t ^ 2)
  let G := fun j t => loss (l j) (c j) t
  have co (i) : Continuous (h i) :=
    continuous_iff_continuousAt.mpr fun t => (hd i t).continuousAt
  have cf (i) : Continuous (F i) :=
    continuous_const.mul (((co i).pow 2).add ((hk i).pow 2))
  have cg (j) : Continuous (G j) := by unfold G loss; fun_prop
  have le (t : ℝ) : (∑ i, F i t) ≤ ∑ j, G j t := by
    simp only [F, G, loss, mul_add, add_mul, sum_add_distrib]
    exact add_le_add (hu t) (hv t)
  have eq : (∑ i, w i * budget (h i) (k i) a b) =
      ∑ i, w i * h i b ^ 2 + ∫ t in a..b, ∑ i, F i t := by
    rw [intervalIntegral.integral_finsetSum (s := univ) (f := F)
      (fun i _ => (cf i).intervalIntegrable a b)]
    simp only [F, intervalIntegral.integral_const_mul]
    simp only [budget, mul_add, sum_add_distrib]
  have ter : (∑ i, w i * h i b ^ 2) ≤ ∑ j, profile (l j) (c j) b := by
    apply (hu b).trans
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (l j-1)]) (hc j)) (Real.exp_pos _).le
  have cF : Continuous (fun t => ∑ i, F i t) := by fun_prop
  have cG : Continuous (fun t => ∑ j, G j t) := by fun_prop
  have le' := intervalIntegral.integral_mono_on hb
    (cF.intervalIntegrable (μ := MeasureTheory.volume) a b) (cG.intervalIntegrable a b)
    (fun t _ => le t)
  rw [eq]
  apply (add_le_add ter le').trans
  rw [intervalIntegral.integral_finsetSum (s := univ) (f := G)
    (fun j _ => (cg j).intervalIntegrable a b), ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro j _
  unfold G
  rw [identity]
  exact decay _ _ _ (hl j) (hc j) ha

/-- A density estimate uniform over residual times chosen by state. See `thm:transfer`. -/
theorem transfer {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (l c : κ → ℝ) (h k : ι → ℝ → ℝ)
    (H : controlled w l c h k) (a b : ℝ) (ha : 1/2 ≤ a) (hb : a ≤ b)
    (f g : ι → ℝ) (ht : ∀ i, ∃ t, a ≤ t ∧ t ≤ b ∧ (g i)^2 ≤ h i t ^ 2) :
    (∑ i, w i * f i * g i)^2 ≤ mass w f * (Real.exp (-2*a) * ∑ j, c j) := by
  have hw := H.1
  apply (cauchy w f g hw).trans
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ mass w f from
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  apply le_trans _ (maximal w l c h k H a b ha hb)
  apply sum_le_sum
  intro i _
  obtain ⟨t, hat, htb, hh⟩ := ht i
  exact mul_le_mul_of_nonneg_left
    (hh.trans (scalarBudget (h i) (k i) (H.2.2.2.1 i) (H.2.2.2.2.1 i) a t b hat htb)) (hw i)

end FasterClock
