module

public import RankTilt.ScaleData

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

open Filter Topology

variable {n d m k j q : ℕ} {s y b : ℝ}

theorem eventual_size (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (p : ℕ) :
    ∀ᶠ i in atTop, sizeScale (n i)^p ≤ (n i:ℝ)/2 := by
  have hn' : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hz := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 p one_ne_zero).comp hn').const_mul
    ((2:ℝ)*16^p)
  simp only [Function.comp_def,one_mul,add_zero,mul_zero] at hz
  filter_upwards [hz.eventually_lt_const zero_lt_one,hn.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hn').eventually_ge_atTop 1] with i hi hn₀ hlog
  change 1 ≤ Real.log (n i) at hlog
  have hn₁ : 0 < (n i:ℝ) := Nat.cast_pos.mpr hn₀
  rw [←mul_div_assoc,div_lt_one hn₁] at hi
  unfold sizeScale
  calc
    _ ≤ (16 * Real.log (n i))^p := pow_le_pow_left₀ (by linarith) (by linarith) p
    _ ≤ _ := by rw [mul_pow]; linarith

theorem log_scale (n d : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0)) :
    Tendsto (fun i => sparsityScale (n i) (d i)) atTop atTop := by
  have hh : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx,?_⟩
    filter_upwards [hd,hn.eventually_gt_atTop 0] with i hi hni
    exact div_pos (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hni)
  have hv : Tendsto (fun i => (n i:ℝ)/d i) atTop atTop := by
    simpa only [Pi.inv_def,inv_div] using hh.inv_tendsto_nhdsGT_zero
  have hu := Real.tendsto_log_atTop.comp hv
  unfold sparsityScale
  exact Tendsto.const_mul_atTop (by norm_num)
    (tendsto_atTop_mono (fun i => le_add_of_nonneg_left zero_le_one) hu)

/-- The finite arithmetic hypotheses hold eventually at every sublinear degree. -/
theorem pointScales (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0)) :
    Tendsto (fun i => Real.log (sparsityScale (n i) (d i))) atTop atTop ∧
    ∀ᶠ i in atTop,
      let y := sparsityScale (n i) (d i)
      pointData (n i) (d i) (m i) (initialCut (n i) (d i) (m i)) (terminalCut (n i))
        (Real.log y) y (sizeScale (n i)) := by
  have hy := log_scale n d hn (hd.mono fun i hi => hi.1) hx
  have hs := Real.tendsto_log_atTop.comp hy
  have hw := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 100 one_ne_zero).comp hy
  simp only [Function.comp_def,one_mul,add_zero] at hw hs
  refine ⟨hs,?_⟩
  filter_upwards [hn.eventually_gt_atTop 0,hd,hx.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hs.eventually_ge_atTop 1000000,hy.eventually_gt_atTop 0,hw.eventually_lt_const zero_lt_one,
    eventual_size n hn 100] with i hp hi hi' hs' hy' hw' hu
  have hn₀ : 0 < (n i:ℝ) := Nat.cast_pos.mpr hp
  have hd₀ : 1 ≤ (d i:ℝ) := Nat.one_le_cast.mpr hi.1
  have he : (n i:ℝ)*d i = 2*m i := by exact_mod_cast hi.2
  refine ⟨hi.1,?_,hi.2,rfl,rfl,rfl,rfl,Real.exp_log hy',hs',
    ((div_lt_one hy').mp hw').le,by nlinarith,by linarith⟩
  have hh := (div_lt_div_iff₀ hn₀ (by norm_num)).mp hi'
  rw [mul_comm,one_mul] at hh
  exact_mod_cast hh.le

end RankTilt
