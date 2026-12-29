module

public import LateClique.Population

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

variable {d : ℕ} {M : ℕ → ℕ}

/-- Indices tending to infinity and smaller than the logarithmic scale. -/
structure Window (M : ℕ → ℕ) : Prop where
  large : Tendsto M atTop atTop
  small : Tendsto (fun m => (M m:ℝ) / log m) atTop (𝓝 0)

lemma log_nat_large : Tendsto (fun m : ℕ => log m) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma Window.real (h : Window M) : Tendsto (fun m => (M m:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.large

lemma Window.log (h : Window M) : Tendsto (fun m => Real.log (M m) / Real.log m) atTop (𝓝 0) := by
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.real
  have h1 := hl.mul h.small
  rw [zero_mul] at h1
  apply h1.congr'
  filter_upwards [h.real.eventually_gt_atTop 0] with m hm
  simp only [Function.comp_apply,id_eq]
  rw [div_mul_div_cancel₀ hm.ne']

lemma Window.fit (h : Window M) (hd : 1 ≤ d) :
    ∀ᶠ m in atTop, 100*d^2 ≤ M m ∧ M m ≤ d*m/2 := by
  filter_upwards [h.large.eventually (eventually_ge_atTop (100*d^2)),
    h.small.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    log_nat_large.eventually_gt_atTop 0] with m hm hs hl
  refine ⟨hm,?_⟩
  have hb : 2*(M m:ℝ) ≤ m := by
    rw [div_lt_iff₀ hl] at hs
    linarith [Real.log_le_self (Nat.cast_nonneg m)]
  have h' : 2*M m ≤ m := by exact_mod_cast hb
  have hh := Nat.mul_le_mul_right m hd
  omega

lemma windows_cube (hm : Tendsto M atTop atTop)
    (hs : Tendsto (fun m : ℕ => (M m:ℝ)^3 / log m) atTop (𝓝 0)) :
    Window M ∧ Window (fun m => M m ^ 3) := by
  refine ⟨⟨hm,?_⟩,⟨(tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hm,by simpa using hs⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [log_nat_large.eventually_gt_atTop 0] with m h using
      div_nonneg (by positivity) h.le
  filter_upwards [hm.eventually (eventually_ge_atTop 1),log_nat_large.eventually_gt_atTop 0]
    with m hm h
  exact div_le_div_of_nonneg_right (le_self_pow₀ (by exact_mod_cast hm) (by decide)) h.le

lemma Window.center_ratio (h : Window M) (d : ℕ) (u : ℝ) :
    Tendsto (fun m => (center d m (M m) + u) / Real.log m) atTop (𝓝 1) := by
  let a : ℝ := ↑(2*(d-1).factorial : ℕ)
  have ha : 0 < a := by unfold a; positivity
  have hll := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_nat_large
  have h1 := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))
  have ht := ((h1.add (hll.const_mul ((d-1:ℕ):ℝ))).sub
      ((log_nat_large.const_div_atTop (Real.log a)).add h.log)).add
      (log_nat_large.const_div_atTop u)
  simp only [mul_zero,add_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [h.real.eventually_gt_atTop 0,log_nat_large.eventually_gt_atTop 0,
      eventually_gt_atTop (0:ℕ)] with m hm hl hn
  simp only [Function.comp_apply,id_eq,center,Nat.cast_mul (2*(d-1).factorial) (M m)]
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_mul ha.ne' hm.ne']
  field_simp

lemma Window.center_large (h : Window M) (d : ℕ) (u : ℝ) :
    Tendsto (fun m => center d m (M m) + u) atTop atTop := by
  apply (log_nat_large.atTop_mul_pos zero_lt_one (h.center_ratio d u)).congr'
  filter_upwards [log_nat_large.eventually_gt_atTop 0] with m h
  rw [mul_div_cancel₀ _ h.ne']

lemma Window.width (h : Window M) (d : ℕ) :
    Tendsto (fun m => width d (M m)) atTop (𝓝 0) :=
  h.real.const_div_atTop _

lemma Window.growth (h : Window M) (d : ℕ) :
    Tendsto (fun m => exp (600*(d:ℝ)^4/M m)) atTop (𝓝 1) := by
  simpa using (h.real.const_div_atTop (600*(d:ℝ)^4)).rexp

end LateClique
