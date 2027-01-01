module

public import CliqueSubdivisions.InsertionEstimate

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Insertion

variable {D : ℕ} {N : ℕ → ℕ}

lemma width_large (hD : 4 ≤ D) (hN : Tendsto N atTop atTop) :
    Tendsto (fun k => width (N k) D) atTop atTop := by
  have hd : (4:ℝ) ≤ D := by exact_mod_cast hD
  have he : 1 / (D:ℝ) < 1 := (div_lt_iff₀ (by linarith : (0:ℝ) < D)).mpr (by linarith)
  exact (tendsto_rpow_atTop (sub_pos.mpr he)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)

lemma width_small (hD : 4 ≤ D) (hN : Tendsto N atTop atTop) :
    Tendsto (fun k => width (N k) D / N k) atTop (𝓝 0) := by
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have ht := (tendsto_rpow_neg_atTop (show 0 < 1/(D:ℝ) by positivity)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
  apply ht.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
  have hn : 0 < (N k:ℝ) := by positivity
  change (N k:ℝ)^(-(1/(D:ℝ))) = _
  rw [width, Real.rpow_sub hn, Real.rpow_neg hn.le, Real.rpow_one]
  field_simp

lemma width_scale (hD : 4 ≤ D) (hN : Tendsto N atTop atTop)
    (a : ℕ → ℕ) (r : ℝ) (ha : Tendsto (fun k => a k / width (N k) D) atTop (𝓝 r)) :
    Tendsto (fun k => (a k:ℝ) / N k) atTop (𝓝 0) := by
  have ht := ha.mul (width_small hD hN)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
  have hw := width_pos hk D
  field_simp

lemma width_power {n : ℕ} (hD : 4 ≤ D) (hn : 0 < n) :
    width n D ^ D * n = (n:ℝ)^D := by
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [width, ← Real.rpow_mul_natCast hnr.le, sub_mul, one_mul, div_mul_cancel₀ _ hd.ne',
    Real.rpow_sub hnr, Real.rpow_one, Real.rpow_natCast, div_mul_cancel₀ _ hnr.ne']

lemma scale_power (hD : 4 ≤ D) (hN : Tendsto N atTop atTop)
    (p : ℕ → ℝ) (hp : Tendsto (fun k => N k * p k) atTop (𝓝 1))
    (f : ℕ → ℝ) (r : ℝ) (hf : Tendsto (fun k => f k / width (N k) D ^ D) atTop (𝓝 r)) :
    Tendsto (fun k => (N k:ℝ) * (f k * p k ^ D)) atTop (𝓝 r) := by
  have ht := hf.mul (hp.pow D)
  rw [one_pow, mul_one] at ht
  apply ht.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
  have hw := width_pos hk D
  rw [mul_pow, ← width_power hD hk]
  field_simp

lemma choose_limit (hD : 4 ≤ D) (hN : Tendsto N atTop atTop)
    (a : ℕ → ℕ) (r : ℝ) (ha : Tendsto (fun k => a k / width (N k) D) atTop (𝓝 r)) :
    Tendsto (fun k => (a k).choose D / width (N k) D ^ D) atTop (𝓝 (r^D / D.factorial)) := by
  have ht (i : ℕ) : Tendsto (fun k => ((a k - i:ℕ):ℝ) / width (N k) D) atTop (𝓝 r) := by
    have hl := ha.sub ((width_large hD hN).const_div_atTop i)
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ha ?_ ?_
    · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (width_pos hk D).le
      rw [sub_le_iff_le_add]
      exact_mod_cast (show a k ≤ a k - i + i by omega)
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (width_pos hk D).le
  have hp := (tendsto_finsetProd (range D) (fun i _ => ht i)).div_const (D.factorial:ℝ)
  rw [prod_const, card_range] at hp
  apply hp.congr
  intro k
  rw [prod_div_distrib, prod_const, card_range, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_assoc,
    mul_div_cancel_left₀ _ (by positivity)]

lemma rates_eventually (hN : Tendsto N atTop atTop) (p q : ℕ → ℝ)
    (hp : Tendsto (fun k => N k * p k) atTop (𝓝 1))
    (hq : Tendsto (fun k => N k * q k) atTop (𝓝 1)) (hpq : ∀ᶠ k in atTop, p k ≤ q k) :
    ∀ᶠ k in atTop, Rates (p k) (q k) := by
  have h₀ := hq.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
  filter_upwards [hpq, hp.eventually_const_lt zero_lt_one, h₀.eventually_lt_const zero_lt_one,
    hN.eventually (eventually_gt_atTop 0)] with k hi hj hk hn
  have hn' : 0 < (N k:ℝ) := by positivity
  dsimp only [Function.comp_apply] at hk
  rw [mul_div_cancel_left₀ _ hn'.ne'] at hk
  exact ⟨(pos_of_mul_pos_right hj hn'.le).le, hi, hk.le⟩

lemma loss_zero (D : ℕ) (hN : Tendsto N atTop atTop) (p q : ℕ → ℝ)
    (hp : Tendsto (fun k => N k * p k) atTop (𝓝 1))
    (hq : Tendsto (fun k => N k * q k) atTop (𝓝 1)) (w b l : ℕ → ℕ)
    (hw : Tendsto (fun k => (w k:ℝ)/N k) atTop (𝓝 0))
    (hb : Tendsto (fun k => (b k:ℝ)/N k) atTop (𝓝 0))
    (hl : Tendsto (fun k => (l k:ℝ)/N k) atTop (𝓝 0)) :
    Tendsto (fun k => loss (N k) D (w k) (b k) (l k) (p k) (q k)) atTop (𝓝 0) := by
  have h₁ := ((hw.add hb).add (hl.const_mul (D:ℝ))).mul hp
  have h₂ := hl.mul (hp.pow 2)
  have ht := ((hq.sub hp).add h₁).add h₂
  norm_num at ht
  apply ht.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
  unfold loss
  field_simp

end Insertion

end CliqueSubdivisions
