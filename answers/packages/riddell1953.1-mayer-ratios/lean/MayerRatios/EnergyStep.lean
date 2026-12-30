module

public import MayerRatios.EnergyFall
public import MayerRatios.CycleUpper
public import MayerRatios.CycleMixed

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ} {H A y t T : ℝ}

def energyScale (C e : ℝ) := Real.sqrt (C * Real.sqrt (e*C^3))

def stepCost (C : ℝ) (k : ℕ) :=
  (Nat.card (Tree (Fin k)) : ℝ) * k * C^(k-1)

def cycleCost (C y : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (n+2:ℝ)/2 * convolution (stepCost C) (fun j => (C*Real.exp 1)^j) n *
      y^(n+1+1)

lemma hit_bound (hf : Repulsive f) (hh : Repulsive h) {C : ℝ} (hc : mass f ≤ C) (n : ℕ) :
    hitLoss f h n ≤ stepCost C n * energyScale C (energy h) := by
  let D := energyScale C (energy h)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  refine (lossUpper hf hh hd (mixedTriangle hf hh hc) n).trans ?_
  have hm : 0 ≤ mass f := hf.pos.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hm hc _) (by positivity)) hd

lemma cycle_bound (hd : 0 < d) (hf : Repulsive f) (hh : Repulsive h) {C : ℝ} (hc : mass f ≤ C)
    (n : ℕ) : convolution (hitLoss f h) (raw f) n ≤
      convolution (stepCost C) (fun j => (C * Real.exp 1)^j) n * energyScale C (energy h) := by
  have hm : 0 < mass f := hf.pos
  have hC : 0 < C := hm.trans_le hc
  rw [convolution,convolution,sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hr : raw f (n-j) ≤ (C*Real.exp 1)^(n-j) := by
    refine (raw_upper hd hf _).trans ?_
    rw [radius, inv_inv]
    have hg : 0 < growth f := Real.exp_pos _
    exact pow_le_pow_left₀ (mul_pos hm hg).le (mul_le_mul hc (growthBounds hd hf).2.1
      hg.le hC.le) _
  rw [mul_right_comm]
  exact mul_le_mul (hit_bound hf hh hc j) hr (raw_pos hd hf _).le
    ((hit_nonneg hf hh j).trans (hit_bound hf hh hc j))

lemma lost_upper (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g) (hle : f ≤ g)
    (hH : 0 < H) (hm : mass g - mass f = H) (hy : 0 < y) (ha : 0 ≤ A)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    lostRate (parcel f g H A y) H A t n ≤
      cycleCost (mass f + H) y n * energyScale (mass f + H) (energy (g-f)) := by
  have hh := (added_repulsive hf hg hle hH hm).1
  have hF := blend_repulsive hf hg hle (Set.Ioo_subset_Icc_self ht)
  cases n with
  | zero =>
    have h := tracks hd hf hg hle (show ∀ x, g x - f x ≤ 1 from hh.le_one) hm hy A
    simpa only [Nat.cast_zero,mul_zero,zero_mul,cycleCost] using (lost_bounds h ht 0).2
  | succ n =>
    rw [lost_eq hd hf hg hle hH hm ht,cycleCost]
    have hM : mass (blend f g t) ≤ mass f + H := by
      rw [← hm,add_sub_cancel]
      refine integral_mono hF.integrable hg.integrable fun x => ?_
      have h := mul_le_mul_of_nonneg_right ht.2.le (sub_nonneg.mpr (hle x))
      unfold blend
      linarith
    have h₁ := cycle_bound hd hF hh hM n
    have hx : curve H A y t ≤ y := mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH.le)
        ht.1.le) ha))
    have h₂ : 0 ≤ convolution (hitLoss (blend f g t) (g-f)) (raw (blend f g t)) n :=
      sum_nonneg fun i _ => mul_nonneg (hit_nonneg hF hh _) (raw_pos hd hF _).le
    have hs := curve_pos H A hy t
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (n+2:ℝ)/2 by positivity))
      (pow_le_pow_left₀ hs.le hx (n+1+1)) (by positivity)
      (mul_nonneg (by positivity) (h₂.trans h₁))).trans_eq ?_
    ring

end
end MayerRatios.Variation
