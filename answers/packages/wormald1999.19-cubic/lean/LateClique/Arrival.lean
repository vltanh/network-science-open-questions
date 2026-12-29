module

public import LateClique.Window

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

variable {d : ℕ} {M : ℕ → ℕ}

lemma Window.trunc_limit (h : Window M) (d : ℕ) (u : ℝ) (r : ℕ) :
    Tendsto (fun m => trunc (r+1) (center d m (M m)+u) / Real.log m ^ r) atTop
      (𝓝 (1/r.factorial)) := by
  induction r with
  | zero =>
    simp [trunc]
  | succ r ih =>
    have hh := ih.mul (tendsto_inv_atTop_zero.comp log_nat_large)
    have ht := hh.add (((h.center_ratio d u).pow (r+1)).div_const (r+1).factorial)
    simp only [mul_zero,zero_add,one_pow] at ht
    apply ht.congr'
    filter_upwards with m
    simp only [Function.comp_apply,trunc_step (r+1),div_pow,pow_succ]
    ring

lemma center_factor {m i : ℕ} (hi : 0 < i) (hm : 0 < m) (hl : 0 < log m)
    (d b : ℕ) (u : ℝ) :
    m * poisson b (center d m i + u) =
      2*i * (exp (-u) * (d-1).factorial *
        (trunc b (center d m i + u) / log m ^ (d-1))) := by
  rw [poisson_eq,neg_add,Real.exp_add,Real.exp_neg]
  rw [center,Real.exp_log (by positivity)]
  push_cast
  field_simp

def normalized (d m i : ℕ) (x : ℝ) : ℝ :=
  m * poisson d x / (2*i)

lemma Window.arrival (h : Window M) (hd : 1 ≤ d) (u : ℝ) :
    Tendsto (fun m => normalized d m (M m) (center d m (M m)+u)) atTop
      (𝓝 (exp (-u))) := by
  have ht := (h.trunc_limit d u (d-1)).const_mul (exp (-u) * (d-1).factorial)
  have hf : 0 < ((d-1).factorial:ℝ) := by positivity
  rw [Nat.sub_add_cancel hd,show exp (-u) * (d-1).factorial * (1 / ((d-1).factorial:ℝ)) =
    exp (-u) by field_simp] at ht
  apply ht.congr'
  filter_upwards [h.large.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
    log_nat_large.eventually_gt_atTop 0] with m hi hm hl
  rw [normalized,center_factor hi hm hl]
  field_simp

lemma Window.miss_limit (h : Window M) (hd : 2 ≤ d) (u : ℝ) :
    Tendsto (fun m => missOne d (M m) m (center d m (M m)+u)) atTop (𝓝 0) := by
  have ht := (((h.growth d).mul h.small).mul
    (h.trunc_limit d u (d-2))).mul_const (2 * exp (-u) * (d-1).factorial)
  simp only [mul_zero,zero_mul,show d-2+1 = d-1 by omega] at ht
  apply ht.congr'
  filter_upwards [h.large.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
    log_nat_large.eventually_gt_atTop 0] with m hi hm hl
  rw [missOne,center_factor hi hm hl]
  have he : Real.log m ^ (d-1) = Real.log m ^ (d-2) * Real.log m :=
    by rw [← pow_succ,show d-2+1=d-1 by omega]
  rw [he]
  ring

lemma Window.deviation (h : Window M) (hd : 1 ≤ d) (u : ℝ)
    {z : ℕ → ℝ} {a c : ℝ} (hz : Tendsto (fun m => z m / (2*M m)) atTop (𝓝 a))
    (hc : 0 < c) (hc' : c ≤ 1/2) (ha : a < (1-c)*exp (-u)) :
    Tendsto (fun m => shortfall d m (center d m (M m)+u) (z m) c) atTop (𝓝 0) := by
  have hpos : 0 < 1-c := by linarith
  have hr := ((hz.div_const (1-c)).sub (h.arrival hd u)).const_mul c
  have hn : c * (a/(1-c) - exp (-u)) < 0 :=
    mul_neg_of_pos_of_neg hc (sub_neg.mpr ((div_lt_iff₀ hpos).mpr (by linarith)))
  have hb := h.real.atTop_mul_neg hn hr
  apply (Real.tendsto_exp_atBot.comp hb).congr'
  filter_upwards [h.real.eventually_gt_atTop 0] with m hm
  simp only [Function.comp_apply,shortfall,normalized]
  congr 1
  field_simp

lemma Window.fast_limit (h : Window M) (hd : 1 ≤ d) {u : ℝ} (hu : u < 0) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧
    Tendsto (fun m => shortfall d m (center d m (M m)+u) (2*M m+1) c) atTop (𝓝 0) := by
  let c := min (1/2) ((1-exp u)/2)
  have he := Real.exp_lt_one_iff.mpr hu
  have hc : 0 < c := lt_min (by norm_num) (by linarith)
  refine ⟨c,hc,min_le_left _ _,?_⟩
  have hz : Tendsto (fun m => (2*(M m:ℝ)+1)/(2*M m)) atTop (𝓝 1) := by
    have ht := (h.real.const_div_atTop (1/2)).const_add 1
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [h.real.eventually_gt_atTop 0] with m hm
    field_simp
  apply h.deviation hd u hz hc (min_le_left _ _)
  rw [Real.exp_neg,← div_eq_mul_inv,lt_div_iff₀ (Real.exp_pos _)]
  linarith [show c ≤ (1-exp u)/2 from min_le_right _ _]

lemma Window.over_estimate (h : Window M) (hd : 2 ≤ d)
    {u c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) {z : ℝ} (hz : z < (1-c) * exp (-u)) :
    Tendsto (fun m =>
      exp (600*(d:ℝ)^4/M m) * normalized d m (M m) (center d m (M m)+u) +
        d * missOne d (M m) m (center d m (M m)+u) / (2*M m) +
        z * shortfall d m (center d m (M m)+u) (2*M m*z) c) atTop (𝓝 (exp (-u))) := by
  have hd' : 1 ≤ d := by omega
  have ht : Tendsto (fun m => 2*(M m:ℝ)*z/(2*M m)) atTop (𝓝 z) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h.real.eventually_gt_atTop 0] with m hm
    field_simp
  have htail := h.deviation hd' u ht hc hc' hz
  have hm : Tendsto (fun m => 2*(M m:ℝ)) atTop atTop :=
    h.real.const_mul_atTop (by norm_num)
  have h1 := ((h.miss_limit hd u).const_mul (d:ℝ)).mul (tendsto_inv_atTop_zero.comp hm)
  have h2 := ((h.growth d).mul (h.arrival hd' u)).add h1
  simpa only [mul_zero,zero_mul,one_mul,add_zero,div_eq_mul_inv,Function.comp_apply]
    using h2.add (htail.const_mul z)

end LateClique
