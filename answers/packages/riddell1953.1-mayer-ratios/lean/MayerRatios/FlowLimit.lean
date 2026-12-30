module

public import MayerRatios.FlowSum
public import MayerRatios.VaryPeak

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ}

lemma parcel_cap (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {H y z : ℝ} (hH : 0 < H) (hm : mass g - mass f = H) (hy : 0 < y) (hyz : y < z)
    (hz : z < radius f) (h : shiftedPoint f H y < shiftedPoint f H z)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    parcel f g H (densityAbs f y) y t n ≤
      densityAbs f z * (shiftedPoint f H y / shiftedPoint f H z)^n := by
  have hzp := hy.trans hyz
  have hp := shift_pos f H hzp
  have hn := shift_pos f H hy
  let q := shiftedPoint f H y / shiftedPoint f H z
  have hq : q ≤ 1 := (div_le_one hp).mpr h.le
  have hq' : 0 < q := div_pos hn hp
  have hD : densityAbs f y ≤ densityAbs f z :=
    hasSum_le (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyz.le _)
      (raw_pos hd hf i).le) (density_sum hd hf hy.le (hyz.trans hz))
        (density_sum hd hf hzp.le hz)
  have h' : curve H (densityAbs f y) y t ≤ curve H (densityAbs f z) z t * q := by
    rw [show q = shiftedPoint f H y / shiftedPoint f H z from rfl,
       ←mul_div_assoc,le_div_iff₀ hp]
    unfold shiftedPoint curve
    rw [mul_mul_mul_comm, mul_mul_mul_comm z, mul_comm z y,←Real.exp_add,←Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith only [mul_nonneg hH.le (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hD))]
  have hu := parcel_bound hd hf hg hfg hm hzp hz ht n
  have hn' := raw_pos hd (blend_repulsive hf hg hfg ht) n
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (curve_pos H _ hy t).le h' (n+1)) hn'.le
  rw [mul_pow,←mul_assoc] at he
  exact he.trans (mul_le_mul hu (pow_le_pow_of_le_one hq'.le hq (Nat.le_succ n))
    (by positivity) (density_pos hd hf hzp hz).le)

lemma cap_sums {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (m : ℝ) :
    let u := fun i : ℕ => m*q^i
    Summable u ∧ Summable (weighted u) ∧ Summable fun i : ℕ => i * weighted u i := by
  intro u
  refine ⟨(summable_geometric_of_lt_one hq hq').mul_left _,?_,?_⟩
  · refine ((geom hq hq').mul_left m).congr fun i => ?_
    unfold weighted u
    ring
  · have h := summable_pow_mul_geometric_of_norm_lt_one 2
      (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq])
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq])
    refine ((h.add h₁).mul_left m).congr fun i => ?_
    unfold weighted u
    ring

theorem approach {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) (g : ℕ → Space d → ℝ) (hg : ∀ j, Repulsive (g j))
    (hle : ∀ j, f ≤ g j) (hm : ∀ j, mass (g j) - mass f = H)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x, g j x - f x ≤ ε)
    {y z : ℝ} (hy : 0 < y) (hyz : y < z) (hz : z < radius f)
    (h : shiftedPoint f H y < shiftedPoint f H z) :
    Tendsto (fun j => densityAbs (g j) (shiftedPoint f H y)) atTop (𝓝 (densityAbs f y)) := by
  let q := shiftedPoint f H y / shiftedPoint f H z
  have hp : 0 < q := div_pos (shift_pos _ _ hy) (shift_pos _ _ (hy.trans hyz))
  have hq : q < 1 := (div_lt_one (shift_pos _ _ (hy.trans hyz))).mpr h
  let u := fun i : ℕ => densityAbs f z * q^i
  obtain ⟨hu₀,hu₁,hu₂⟩ := cap_sums hp.le hq (densityAbs f z)
  let K := H * ∑' i, weighted u i
  let M := ∑' i : ℕ, i * weighted u i
  let B := M * Real.exp (K+1)
  have h₀ := density_sum hd hf hy.le (hyz.trans hz)
  have hA := density_pos hd hf hy (hyz.trans hz)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let ε := δ / (|B|+1)
  have he₀ : 0 < ε := by unfold ε; positivity
  filter_upwards [he ε he₀] with j hj
  have hu := parcel_cap hd hf (hg j) (hle j) hH (hm j) hy hyz hz h
  have ht := tracks hd hf (hg j) (hle j) hj (hm j) hy (densityAbs f y)
  have h₁ := h₀
  rw [←parcel_zero f (g j) H (densityAbs f y)] at h₁
  obtain ⟨h₂,h₃⟩ := Path.error_bound ht hu hu₀ hu₁ hu₂ hH.le hA.le h₁ he₀.le
  rw [parcel_one] at h₂ h₃
  change 0 ≤ densityAbs f y - densityAbs (g j) (shiftedPoint f H y) at h₂
  rw [dist_comm,Real.dist_eq,abs_of_nonneg h₂]
  refine h₃.trans_lt (show ε*B < δ from ?_)
  calc
    _ < ε * (|B| + 1) := mul_lt_mul_of_pos_left
          ((le_abs_self B).trans_lt (lt_add_one _)) he₀
    _ = δ := div_mul_cancel₀ _ (by positivity)

end
end MayerRatios.Variation
