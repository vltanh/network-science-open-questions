module

public import ReceiverTest.DenseTransport
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

variable {n : ℕ} {d L : ℝ}

def sixthRoot (n : ℕ) := (n:ℝ) ^ (1/6:ℝ)

lemma sixth_power (n : ℕ) : sixthRoot n ^ 6 = (n:ℝ) := by
  unfold sixthRoot
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma sixth_ge (hn : 0 < n) : 1 ≤ sixthRoot n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

lemma sixth_sqrt (n : ℕ) : Real.sqrt n = sixthRoot n ^ 3 := by
  have hv : 0 ≤ sixthRoot n := by unfold sixthRoot; positivity
  rw [← Real.sqrt_sq (show 0 ≤ sixthRoot n ^ 3 by positivity), ← pow_mul, sixth_power]

lemma sixth_small (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, B*sixthRoot n^2*Real.log n^8 ≤ ε*Real.sqrt n := by
  have h := (isLittleO_log_rpow_rpow_atTop (8:ℕ)
    (by norm_num : (0:ℝ) < 1/6)).tendsto_div_nhds_zero
  have hp := (h.comp tendsto_natCast_atTop_atTop).const_mul B
  rw [mul_zero] at hp
  filter_upwards [eventually_gt_atTop 0, hp.eventually_lt_const he] with n hn hu
  have hr : 0 < sixthRoot n := zero_lt_one.trans_le (sixth_ge hn)
  have hv : B * Real.log n^8 < ε*sixthRoot n := by
    rw [← div_lt_iff₀ hr]
    simpa only [Function.comp_def,Real.rpow_natCast,← mul_div_assoc,sixthRoot] using hu
  rw [sixth_sqrt]
  linarith only [mul_le_mul_of_nonneg_right hv.le (sq_nonneg (sixthRoot n))]

lemma dense_scale (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 1 ≤ Real.log n ∧
      ∀ d : ℝ, Real.log n ^ 10 ≤ d → 1 ≤ d ∧ 0 < radius n d ∧
        5000*L^3*radius n d ≤ 1 := by
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 4,hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop (5000*L^3)] with n hn hi hu
  have hi' : 1 ≤ Real.log n := hi
  have hu' : 5000*L^3 ≤ Real.log n := hu
  have hp := zero_lt_one.trans_le hi'
  refine ⟨hn,hi',?_⟩
  intro d hd
  have h₁ := (one_le_pow₀ hi').trans hd
  have h₂ : 0 < d := zero_lt_one.trans_le h₁
  refine ⟨h₁, by unfold radius; positivity, ?_⟩
  rw [radius, ← mul_div_assoc, div_le_one (Real.sqrt_pos.mpr h₂)]
  calc
    _ ≤ Real.log n * Real.log n ^ 2 := mul_le_mul_of_nonneg_right hu' (sq_nonneg _)
    _ = Real.log n ^ 3 := by ring
    _ ≤ Real.log n ^ 5 := pow_le_pow_right₀ hi' (by decide)
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      rwa [← pow_mul]

lemma power_scale (hn : 0 < n) (hd : 0 < d) : d^3 ≤ (n:ℝ)^2 ↔ d ≤ sixthRoot n^4 := by
  have hp : 0 < sixthRoot n := zero_lt_one.trans_le (sixth_ge hn)
  have he : (n:ℝ)^2 = (sixthRoot n^4)^3 := by
    rw [← sixth_power n, ← pow_mul, ← pow_mul]
  rw [he,pow_le_pow_iff_left₀ hd.le (by positivity) (by decide : 3 ≠ 0)]

lemma sr_sq (n : ℕ) (hd : 0 < d) : d*radius n d^2 = Real.log n^4 := by
  rw [radius, div_pow, Real.sq_sqrt hd.le, mul_div_cancel₀ _ hd.ne', ← pow_mul]

lemma lower_scale (hn : 0 < n) (hd : 0 < d) (hl : 1 ≤ Real.log n)
    (h : d^3 ≤ (n:ℝ)^2) :
    d/n ≤ radius n d ∧
      approximateError n (d/n) d (radius n d) ≤ 3*sixthRoot n^2*Real.log n^8 := by
  have hu := (power_scale hn hd).mp h
  have hr := sixth_ge hn
  have ht := zero_lt_one.trans_le hr
  have hs : Real.sqrt d ≤ sixthRoot n^2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨sq_nonneg _,by rwa [← pow_mul]⟩
  have hv : 0 < (n:ℝ) := by positivity
  have hl' := zero_lt_one.trans_le hl
  constructor
  · rw [radius,div_le_div_iff₀ hv (Real.sqrt_pos.mpr hd)]
    calc
      _ ≤ sixthRoot n ^ 4 * sixthRoot n^2 := mul_le_mul hu hs (Real.sqrt_nonneg _) (by positivity)
      _ = n := by rw [← pow_add, sixth_power]
      _ ≤ _ := le_mul_of_one_le_left hv.le (one_le_pow₀ hl)
  have h₁ : n*d*(d/n)^2*radius n d^2 ≤ sixthRoot n ^ 2 * Real.log n^8 := by
    have hb : d^2 /(n:ℝ) ≤ sixthRoot n^2 := by
      rw [div_le_iff₀ hv]
      apply (pow_le_pow_left₀ hd.le hu 2).trans
      rw [← sixth_power n, ← pow_mul, ← pow_add]
    rw [show n*d*(d/n)^2*radius n d^2 = d^2/(n:ℝ) * (d*radius n d^2) by field_simp,
      sr_sq n hd]
    exact mul_le_mul hb (pow_le_pow_right₀ hl (by decide)) (by positivity) (by positivity)
  have h₂ : d^2*radius n d^3 ≤ sixthRoot n^2 * Real.log n^8 := by
    have he : d^2*radius n d^3 = Real.sqrt d * Real.log n^6 := by
      unfold radius
      have hp := Real.sqrt_pos.mpr hd
      field_simp
      rw [show Real.sqrt d ^ 4 = d^2 by rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt hd.le]]
    rw [he]
    exact mul_le_mul hs (pow_le_pow_right₀ hl (by decide)) (by positivity) (by positivity)
  have h₃ : d*radius n d^2 ≤ sixthRoot n^2 * Real.log n^8 := by
    rw [sr_sq n hd]
    exact (pow_le_pow_right₀ hl (show 4 ≤ 8 by decide)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr))
  unfold approximateError
  linarith only [h₁,h₂,h₃]

lemma upper_scale (hn : 0 < n) (hd : 0 < d) (h : (n:ℝ)^2 < d^3) :
    n*d*radius n d^4 + d^2*radius n d^4 ≤ 2*sixthRoot n^2*Real.log n^8 := by
  have hu := lt_of_not_ge (mt (power_scale hn hd).mpr h.not_ge)
  have hr := sixth_ge hn
  have hs : (n:ℝ)/d ≤ sixthRoot n^2 := by
    rw [div_le_iff₀ hd]
    apply le_trans _ (mul_le_mul_of_nonneg_left hu.le (sq_nonneg _))
    rw [← pow_add, sixth_power]
  have h₁ : d^2*radius n d^4 = Real.log n^8 := by
    rw [show 4=2*2 from rfl,pow_mul,← mul_pow,sr_sq n hd,← pow_mul]
  rw [show n*d*radius n d^4 = n/d * (d^2*radius n d^4) by field_simp,h₁]
  have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ Real.log n^8 by positivity)
  have hv := le_mul_of_one_le_left (show 0 ≤ Real.log n^8 by positivity)
    (show 1 ≤ sixthRoot n^2 from one_le_pow₀ hr)
  linarith only [ht,hv]

lemma deterministic_error {δ : ℝ} (hδ : 0 < δ) (hL : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Fin n → ℝ) (b c C d : ℝ) (A : Digraph n),
      1 ≤ Real.log n → Setup x b c C (d/n) d L (radius n d) → Good x b A d (radius n d) →
      |receiverGain A - quadraticScore x b A - columnRemainder x b A| ≤ δ*Real.sqrt n := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [sixth_small (15*cost L) (half_pos hδ),
      hlog.eventually_ge_atTop (4/δ), eventually_gt_atTop 0] with n h₀ h₁ hn
  intro x b c C d A hl p hg
  have hd := zero_lt_one.trans_le p.hd1
  have hc : 0 < cost L := by unfold cost; positivity
  rcases le_or_gt (d^3) ((n:ℝ)^2) with hu|hu
  · obtain ⟨hq,ha⟩ := lower_scale hn hd hl hu
    apply (p.low_error hg hu hq).trans
    linarith only [mul_le_mul_of_nonneg_left ha hc.le,h₀,
      show 0 ≤ δ*Real.sqrt n by positivity]
  · have h₁' : 4/δ ≤ Real.log n := h₁
    have ht : 2*(Real.sqrt n/Real.log n) ≤ δ/2*Real.sqrt n := by
      rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hl)]
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp h₁')
        (Real.sqrt_nonneg n)]
    apply (p.high_error hg hu).trans
    linarith only [ht,h₀,mul_le_mul_of_nonneg_left (upper_scale hn hd hu) hc.le,
      show 0 ≤ cost L * sixthRoot n^2*Real.log n^8 by positivity]

/-- On the good event the likelihood error is uniformly negligible on the square-root scale. -/
lemma on_good (x : Odds) (b : ℕ → ℝ) (hc : comparable x b) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      ∀ A : Digraph n, Good (x n) (b n) A (degree x n) (radius n (degree x n)) →
        |receiverGain A - quadraticScore (x n) (b n) A - columnRemainder (x n) (b n) A| ≤
          δ*Real.sqrt n := by
  obtain ⟨c,C,hc,hC,h⟩ := hc
  obtain ⟨L,hL,hu⟩ := uniform_setup c C hc hC
  filter_upwards [dense_scale L,deterministic_error hδ hL] with n hs he
  intro hd A hg
  obtain ⟨hn,hl,hp⟩ := hs
  obtain ⟨h₁,h₂,h₃⟩ := hp _ hd
  have hn' : 0 < n := by omega
  refine he _ _ c C _ _ hl (hu ⟨hc,hC,h n hn'⟩ hn rfl ?_ h₁ h₂ h₃) hg
  exact (mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm

end Dense
end ReceiverTest
