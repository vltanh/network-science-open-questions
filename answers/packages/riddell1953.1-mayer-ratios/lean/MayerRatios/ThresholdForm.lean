module

public import MayerRatios.ThresholdRadius

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ} {D u : ℝ → ℝ} {G : ℂ → ℂ}

def poly {k : ℕ} (c : Fin k → ℝ) (x : ℝ) := ∑ i, c i * x ^ i.val

lemma moment_form (hc : Arc a G u D) {k : ℕ} (c : Fin k → ℝ) (l : ℕ) :
    hankel (fun n => integralMoment a D (n+l)) k c =
      (∫ y in Set.Icc 0 (Real.pi/a), D y^(l+1) * (poly c (D y))^2) / Real.pi := by
  let K := Set.Icc 0 (Real.pi/a)
  let g := fun (i j : Fin k) y => c i * c j * D y^(i.val+j.val+l+1)
  have hi (i j : Fin k) : IntegrableOn (g i j) K :=
    (continuousOn_const.mul (hc.contD.pow _)).integrableOn_Icc
  have he (y : ℝ) : D y^(l+1) * (poly c (D y))^2 = ∑ i, ∑ j, g i j y := by
    unfold poly
    rw [sq,Finset.sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [g,pow_add]
    ring
  simp only [he]
  change hankel _ k c = (∫ y in K, (∑ i, ∑ j, g i j y)) / _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,sum_div,hankel]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => hi i j,sum_div]
  apply sum_congr rfl
  intro j _
  unfold g
  rw [integral_const_mul,integralMoment,mul_div_assoc]

lemma square_bound (hc : Arc a G u D) (k : ℕ) (c : Fin k → ℝ) :
    hankel (fun n => integralMoment a D (n+2)) k c ≤
      D 0 ^ 2 * hankel (integralMoment a D) k c := by
  have hz := moment_form hc c 0
  simp only [Nat.add_zero] at hz
  rw [moment_form hc c 2,hz,← mul_div_assoc,← integral_const_mul]
  have hp : ContinuousOn (fun y => poly c (D y)) (Set.Icc 0 (Real.pi/a)) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hc.contD.pow _)
  refine div_le_div_of_nonneg_right (setIntegral_mono_on
    ((hc.contD.pow _).mul (hp.pow _)).integrableOn_Icc
    (continuousOn_const.mul ((hc.contD.pow _).mul (hp.pow _))).integrableOn_Icc
    measurableSet_Icc ?_) Real.pi_pos.le
  intro y hy
  obtain ⟨hn,hu⟩ := hc.range hy
  rw [pow_add,mul_assoc,show 0+1 = 1 from rfl]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hu _) (by positivity)

lemma definite {f : Space 1 → ℝ} (hf : Repulsive f) (hc : Arc a G u D)
    (hm : ∀ n, moment f n = integralMoment a D n) (k : ℕ) (c : Fin k → ℝ)
    (hn : c ≠ 0) : 0 < hankel (moment f) k c := by
  refine strictHankel (by decide) hf ?_ k c hn
  intro m b
  have hz := moment_form hc b 0
  simp only [Nat.add_zero] at hz
  rw [funext hm,hz]
  refine div_nonneg (integral_nonneg_of_ae ?_) Real.pi_pos.le
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact mul_nonneg (pow_nonneg (hc.range hy).1 _) (sq_nonneg _)

end
end MayerRatios.Threshold
