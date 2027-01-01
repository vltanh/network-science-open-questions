module

public import CliqueSubdivisions.GrowthTransfer

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Growth

def test (D : ℕ) (b : ℕ → ℕ) (x : ℝ) (n : ℕ) :=
  (n:ℝ) / 2 * (1 + (radius D b n / 2) * tilt D b x n)

namespace Regime

variable {D : ℕ} {b : ℕ → ℕ} (h : Regime D b)
include h

lemma exact_time (x : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ test D b x n ∧ growthScale n D (b n) (test D b x n) = x := by
  filter_upwards [eventually_gt_atTop 0, h.radius_pos, h.bpos, h.tilt_pos x] with n hn hr hb ht
  have hd := h.Dpos
  unfold test
  refine ⟨by positivity, ?_⟩
  change (D:ℝ) * Real.sqrt (b n) * ((2 * _ / n - 1) / (radius D b n / 2) - 1) = _
  rw [tilt]
  field_simp
  ring

lemma rounded (x : ℝ) :
    Tendsto (fun n => growthScale n D (b n) (growthStep n D (b n) x)) atTop (𝓝 x) := by
  have hl := h.slope_zero.const_sub x
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [h.exact_time x, h.slope_pos] with n hn hs
    have ha := affine D b n (test D b x n) (growthStep n D (b n) x)
    rw [hn.2] at ha
    have hm : test D b x n - growthStep n D (b n) x ≤ 1 := by
      change test D b x n - (⌊test D b x n⌋₊ : ℝ) ≤ 1
      linarith only [Nat.lt_floor_add_one (test D b x n)]
    linarith only [ha, mul_le_of_le_one_right hs.le hm]
  filter_upwards [h.exact_time x, h.scale_strict] with n hn hs
  exact (hs.monotone (Nat.floor_le hn.1)).trans_eq hn.2

lemma arrived (x : ℝ) :
    ∀ᶠ n in atTop, ∀ π : Ordering n,
      hubs D (b n) (reveal π (growthStep n D (b n) x)) ↔
        ∃ m, arrives (hubs D (b n)) π m ∧ growthScale n D (b n) m ≤ x := by
  filter_upwards [h.exact_time x, h.scale_strict] with n hn hs
  intro π
  constructor
  · intro hp
    have hex : ∃ m, hubs D (b n) (reveal π m) := ⟨_, hp⟩
    have ht := Nat.find_min' hex hp
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hi => Nat.find_min hex hi⟩, ?_⟩
    exact (hs.monotone ((Nat.cast_le.mpr ht).trans (Nat.floor_le hn.1))).trans_eq hn.2
  rintro ⟨m, hm, hmx⟩
  have ht : (m:ℝ) ≤ test D b x n := hs.le_iff_le.mp (hmx.trans_eq hn.2.symm)
  exact hubs_mono D (b n) (reveal_mono π (Nat.le_floor ht)) hm.1

end Regime

end Growth

theorem growth_bound (D : ℕ) (b : ℕ → ℕ) (C : ℝ)
    (hc : ∀ᶠ n in atTop, (b n:ℝ) ≤ C * (n:ℝ)^(1/(2*((D:ℝ)+1)))) :
    Tendsto (fun n => (b n:ℝ)^(D+1)/n) atTop (𝓝 0) := by
  have hu := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop
    (C^(D+1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hc, eventually_gt_atTop 0] with n hn hn'
  have hpos : 0 < (n:ℝ) := by positivity
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) hn (D+1)
  rw [mul_pow, ← Real.rpow_mul_natCast hpos.le, Nat.cast_add, Nat.cast_one,
    show 1/(2*((D:ℝ)+1))*((D:ℝ)+1) = 1/2 by field_simp, ← Real.sqrt_eq_rpow] at ht
  refine (div_le_div_of_nonneg_right ht hpos.le).trans_eq ?_
  rw [Function.comp_apply, div_eq_div_iff hpos.ne' (Real.sqrt_pos.mpr hpos).ne',
    mul_assoc, ← sq, Real.sq_sqrt hpos.le]

theorem growing_supply_limit (D : ℕ) (hD : 4 ≤ D) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hs : Tendsto (fun n => (b n:ℝ)^(D+1)/n) atTop (𝓝 0)) (m : ℕ → ℕ) :
    let scale := fun n => growthScale n D (b n) (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n => hubs D (b n) (reveal π (m n)))
    (∀ x : ℝ, Tendsto scale atTop (𝓝 x) →
      Tendsto q atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  have h : Growth.Regime D b := ⟨hD, hb, hs⟩
  simpa only [cdf_eq_real] using h.fixed m

theorem growing_step_limit (D : ℕ) (hD : 4 ≤ D) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hs : Tendsto (fun n => (b n:ℝ)^(D+1)/n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      hubs D (b n) (reveal π (growthStep n D (b n) x)))) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  have h : Growth.Regime D b := ⟨hD, hb, hs⟩
  exact (growing_supply_limit D hD b hb hs (fun n => growthStep n D (b n) x)).1 x (h.rounded x)

theorem growing_arrival_limit (D : ℕ) (hD : 4 ≤ D) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hs : Tendsto (fun n => (b n:ℝ)^(D+1)/n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (hubs D (b n)) π m ∧ growthScale n D (b n) m ≤ x)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  have h : Growth.Regime D b := ⟨hD, hb, hs⟩
  apply (growing_step_limit D hD b hb hs x).congr'
  exact (h.arrived x).mono fun _ hn => prob_congr hn

theorem growing_subdivision_limit (D : ℕ) (hD : 4 ≤ D) (k : ℕ → ℕ)
    (H : ∀ n, SimpleGraph (Fin (k n))) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hs : Tendsto (fun n => (b n:ℝ)^(D+1)/n) atTop (𝓝 0))
    (hhit : Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (hubs D (b n)) π m ∧ arrives (occurs (H n)) π m)) atTop (𝓝 1)) (x : ℝ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (occurs (H n)) π m ∧ growthScale n D (b n) m ≤ x)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  let F (n : ℕ) (π : Ordering n) := ∃ m, arrives (hubs D (b n)) π m ∧ arrives (occurs (H n)) π m
  let A (n : ℕ) (π : Ordering n) := ∃ m, arrives (hubs D (b n)) π m ∧ growthScale n D (b n) m ≤ x
  let B (n : ℕ) (π : Ordering n) := ∃ m, arrives (occurs (H n)) π m ∧ growthScale n D (b n) m ≤ x
  have he (n : ℕ) (π : Ordering n) (hf : F n π) : A n π ↔ B n π := by
    obtain ⟨m, ha, hb'⟩ := hf
    constructor
    · rintro ⟨j, hj, ht⟩
      exact ⟨m, hb', (first_unique hj ha) ▸ ht⟩
    rintro ⟨j, hj, ht⟩
    exact ⟨m, ha, (first_unique hj hb') ▸ ht⟩
  have h₀ : Tendsto (fun n => prob uniformOrder (fun π => ¬ F n π)) atTop (𝓝 0) := by
    simpa only [prob_not (uniform_sum _), F, sub_self] using hhit.const_sub 1
  have ht := growing_arrival_limit D hD b hb hs x
  have hl := ht.sub h₀
  have hu := ht.add h₀
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · exact fun n => sub_le_iff_le_add.mpr
      (prob_add uniform_nonneg fun π ha hb' hf => hb' ((he n π hf).mp ha))
  exact fun n => prob_add uniform_nonneg fun π hb' ha hf => ha ((he n π hf).mpr hb')

end CliqueSubdivisions
