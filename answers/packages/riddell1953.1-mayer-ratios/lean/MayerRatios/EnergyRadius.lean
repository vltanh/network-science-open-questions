module

public import MayerRatios.EnergyFall

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ} {H A y t T : ℝ}

lemma charge_below (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g)
    (hle : f ≤ g) (hm : mass g - mass f = H) {z B : ℝ}
    (hz : 0 < z) (hr : z ≤ radius f)
    (hb : ∀ᶠ N : ℕ in atTop, ∑ i ∈ range N, raw f i * z^(i+1) ≤ B) :
    z * Real.exp (-H*B) ≤ radius g := by
  have hH := (mass_inc hf hg hle).trans_eq hm
  have h : Tendsto (fun x => x * Real.exp (-H*B)) (𝓝[<] z) (𝓝 (z * Real.exp (-H*B))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds hz)] with x hx hx'
  have hl : 0 < x := hx'
  have hu : x < z := hx
  refine le_trans ?_ (bound_shift hd hf hg hle hm hl (hu.trans_le hr))
  have hD : densityAbs f x ≤ B := by
    refine le_of_tendsto (density_sum hd hf hl.le (hu.trans_le hr)).tendsto_sum_nat ?_
    filter_upwards [hb] with n hn
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl.le hu.le _) (raw_pos hd hf i).le).trans hn
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr hH))) hl.le

lemma curve_from_hit (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g) (hle : f ≤ g)
    (hH : 0 < H) (hm : mass g - mass f = H) (hy : y ∈ Set.Ioo 0 (radius f))
    (hT : T ∈ Set.Ioo (0:ℝ) 1) {E : ℝ} (hE : 0 ≤ E)
    (hl : ∀ t ∈ Set.Ioo (0:ℝ) T, t^3 * E ≤ 2 * hitLoss (blend f g t) (g-f) 2) :
    let z := shiftedPoint f (T*H) y
    let B := densityAbs f y - z^4 * E * T^4 / 4
    z * Real.exp (-((1-T)*H)*B) ≤ radius g := by
  intro z B
  let A := densityAbs f y
  let p := parcel f g H A y
  have ha := density_pos hd hf hy.1 hy.2
  have ht₀ := Set.Ioo_subset_Icc_self hT
  have hgap := added_repulsive hf hg hle hH hm
  have hpos := shift_pos f (T*H) hy.1
  have hp : Path p H A 1 := tracks hd hf hg hle
    (fun x => (sub_le_self _ (hf.nonneg x)).trans (hg.le_one x)) hm hy.1 _
  have h₀ : HasSum (p 0) A := by
    unfold p A
    rw [parcel_zero]
    exact density_sum hd hf hy.1.le hy.2
  have ht := blend_repulsive hf hg hle ht₀
  have heq : mass (blend f g T) = mass f + T*H := by
    unfold mass
    rw [← hgap.2,mass,← integral_const_mul,← integral_add hf.integrable
      (hgap.1.integrable.const_mul T)]
    rfl
  have hle' : blend f g T ≤ g := by
    intro x
    have h := mul_le_mul_of_nonneg_right ht₀.2 (sub_nonneg.mpr (hle x))
    unfold blend
    linarith
  have hz : z = curve H A y T := by simp only [z,A,shiftedPoint,curve,neg_mul,mul_comm T H]
  have h₁ : z ≤ radius (blend f g T) :=
    bound_shift hd hf ht (fun x => le_add_of_nonneg_right
      (mul_nonneg hT.1.le (sub_nonneg.mpr (hle x)))) (by rw [heq]; ring) hy.1 hy.2
  refine charge_below hd ht hg hle' (by rw [heq,← hm]; ring) hpos h₁ ?_
  have hn (t) (ht : t ∈ Set.Ioo (0:ℝ) T) :
      z^4 * E * t^3 ≤ lostRate p H A t 3 := by
    have hi : t ∈ Set.Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT.2⟩
    have ht' := blend_repulsive hf hg hle (Set.Ioo_subset_Icc_self hi)
    have hx : z ≤ curve H A y t := by
      rw [hz]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonpos_left ht.2.le (neg_nonpos.mpr hH.le)) ha.le)) hy.1.le
    have h₂ : hitLoss (blend f g t) (g-f) 2 ≤
        convolution (hitLoss (blend f g t) (g-f)) (raw (blend f g t)) 2 := by
      unfold convolution
      refine le_trans ?_ (single_le_sum (f := fun j =>
        hitLoss (blend f g t) (g-f) j * raw (blend f g t) (2-j))
        (fun i _ => mul_nonneg (hit_nonneg ht' hgap.1 i) (raw_pos hd ht' _).le)
        (mem_range.mpr (Nat.lt_succ_self 2)))
      rw [Nat.sub_self, raw_zero ht', mul_one]
    have hb : t^3 * E ≤ (↑(2:ℕ)+2:ℝ)/2 * convolution (hitLoss (blend f g t) (g-f))
        (raw (blend f g t)) 2 := by
      norm_num
      linarith only [hl t ht,h₂]
    rw [show p = parcel f g H A y from rfl,lost_eq hd hf hg hle hH hm hi A y 2]
    exact (show z^4 * E * t^3 = t^3 * E * z^4 by ring).trans_le
      (mul_le_mul hb (pow_le_pow_left₀ hpos.le hx 4) (pow_nonneg hpos.le _)
        ((mul_nonneg (pow_nonneg ht.1.le _) hE).trans hb))
  filter_upwards [eventually_ge_atTop 4] with N hN
  refine le_sub_iff_add_le.mpr ?_
  rw [hz] at *
  exact fall hp hH.le h₀ hT hn (show 3 < N from hN)

end
end MayerRatios.Variation
