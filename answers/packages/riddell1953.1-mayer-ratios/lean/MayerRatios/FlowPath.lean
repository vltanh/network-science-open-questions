module

public import MayerRatios.FlowBond

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ}

variable {H ε y A : ℝ}

lemma parcel_zero (f g : Space d → ℝ) (H A y : ℝ) :
    parcel f g H A y 0 = fun n => raw f n * y^(n+1) := by
  ext n
  simp [parcel,curve,blend_zero]

lemma parcel_one (f g : Space d → ℝ) (H y : ℝ) : parcel f g H (densityAbs f y) y 1 =
    fun n => raw g n * shiftedPoint f H y ^ (n+1) := by
  ext n
  simp [parcel,curve,blend_one,shiftedPoint]

lemma join_tilt (u : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    join (fun k => u k * x^(k+1)) (n+1) =
      (n+2:ℝ)/2 * convolution u u n * x^(n+1+1) := by
  rw [weighted_conv,convolution,convolution,mul_assoc,sum_mul]
  refine congrArg ((n+2:ℝ)/2 * ·) (sum_congr rfl fun k hk => ?_)
  have hk' := mem_range.mp hk
  rw [mul_mul_mul_comm,←pow_add,show k+1+(n-k+1) = n+1+1 by omega]

lemma tracks (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    (hε : ∀ x, g x - f x ≤ ε) (hm : mass g - mass f = H)
    (hy : 0 < y) (A : ℝ) : Path (parcel f g H A y) H A ε := by
  have hq := bondVariation hd hf hg hfg hε
  have ht (s) (hs : s ∈ Set.Icc (0:ℝ) 1) := blend_repulsive hf hg hfg hs
  constructor
  · intro n
    refine ContinuousOn.mul ?_ (fun t _ => (curve_d H A y t n).continuousAt.continuousWithinAt)
    cases n with
    | zero => exact continuousOn_const.congr (fun s hs => raw_zero (ht s hs))
    | succ n => exact (hq n).1
  · exact fun t h n => mul_nonneg (raw_pos hd (ht t h) n).le (pow_nonneg (curve_pos H A hy t).le _)
  intro t h n
  have hx := curve_pos H A hy t
  have h₀ : 0 ≤ ε := (sub_nonneg.mpr (hfg 0)).trans (hε 0)
  cases n with
  | zero =>
    have he : (fun s => parcel f g H A y s 0) =ᶠ[𝓝 t]
        fun s => curve H A y s ^ (0+1 : ℕ) := by
      filter_upwards [Icc_mem_nhds h.1 h.2] with s hs
      exact congrArg (· * curve H A y s ^ (0+1 : ℕ)) (raw_zero (ht s hs)) |>.trans (one_mul _)
    refine ⟨_,(curve_d H A y t 0).congr_of_eventuallyEq he,?_⟩
    simp only [weighted,parcel,raw_zero (ht t ⟨h.1.le,h.2.le⟩), join, forward, ite_true,
      Nat.cast_zero,zero_mul,mul_one,one_mul,mul_zero,zero_add,neg_mul,neg_add_cancel,sub_self]
    exact ⟨le_rfl,le_rfl,le_rfl⟩
  | succ n =>
    obtain ⟨b,hb,hb₀,hb₁,hb₂⟩ := (hq n).2 t h
    let u := raw (blend f g t)
    let x := curve H A y t
    have ht' : HasDerivAt (fun s => parcel f g H A y s (n+1))
        (b*x^(n+1+1) - H*A*weighted (parcel f g H A y t) (n+1)) t := by
      convert hb.mul (curve_d H A y t (n+1)) using 1
      · rfl
      · unfold weighted parcel x
        ring
    refine ⟨_,ht',?_⟩
    rw [hm] at hb₁ hb₂
    rw [sub_add_cancel]
    have hj : join (parcel f g H A y t) (n+1) =
        (n+2:ℝ)/2 * convolution u u n * x^(n+1+1) := join_tilt _ _ _
    rw [hj]
    have hbnd := (raw_pos hd (ht t ⟨h.1.le,h.2.le⟩) (n+1)).le
    have h₁ := pow_nonneg hx.le (n+1+1)
    refine ⟨mul_nonneg hb₀ h₁,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right hb₁ h₁).trans_eq (by unfold u x; ring)
    unfold weighted parcel u x
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right hb₂ h₁,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h₀
        (show (0:ℝ) ≤ n+1 by positivity)) (show (0:ℝ) ≤ n+2 by positivity)) hbnd) h₁]

lemma parcel_bound (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    (hm : mass g - mass f = H) (hy : 0 < y) (hr : y < radius f)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    parcel f g H (densityAbs f y) y t n ≤ densityAbs f y := by
  have he (x) : g x - f x ≤ 1 := (sub_le_self _ (hf.nonneg x)).trans (hg.le_one x)
  have hp := tracks hd hf hg hfg he hm hy (densityAbs f y)
  have h₀ := density_sum hd hf hy.le hr
  rw [←parcel_zero f g H (densityAbs f y)] at h₀
  exact (single_le_sum (fun i _ => hp.nonneg t ht i) (mem_range.mpr (Nat.lt_succ_self n))).trans
    (forward_bound hp (hm ▸ mass_inc hf hg hfg) h₀ _ t ht)

lemma curve_end (f : Space d → ℝ) (H : ℝ) (y : ℝ) :
    curve H (densityAbs f y) y 1 = shiftedPoint f H y := by simp [curve,shiftedPoint]

lemma shift_pos (f : Space d → ℝ) (H : ℝ) {y : ℝ} (hy : 0 < y) : 0 < shiftedPoint f H y :=
  mul_pos hy (Real.exp_pos _)

lemma bound_shift (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    (hm : mass g - mass f = H) (hy : 0 < y) (hr : y < radius f) :
    shiftedPoint f H y ≤ radius g := by
  refine series_to_radius hd hg (M := densityAbs f y) (shift_pos _ _ hy) fun n => ?_
  have h := parcel_bound hd hf hg hfg hm hy hr (Set.right_mem_Icc.mpr zero_le_one) n
  rwa [parcel_one] at h


end
end MayerRatios.Variation
