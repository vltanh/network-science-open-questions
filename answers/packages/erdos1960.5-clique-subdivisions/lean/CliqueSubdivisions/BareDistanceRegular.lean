module

public import CliqueSubdivisions.BareDistanceGeometric

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {δ z : ℝ} {n : ℕ} {S : EdgeSet n}

lemma distance_cost (S : EdgeSet n) :
    0 ≤ (coreCost S:ℝ) - coreSurplus S := by
  apply sub_nonneg.mpr
  apply Nat.cast_le.mpr
  unfold coreCost coreSurplus
  apply sum_le_sum
  exact fun _ _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

lemma distance_size (hδ : δ ≤ 1/16) (hz : 0 < z) (hs : z ≤ 1/10000)
    (hg : 256 ≤ surplusScale n z) (h : Regular z (δ/100) S) :
    32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S := by
  have hg₀ : 0 < surplusScale n z := by linarith only [hg]
  have he : 9000 * surplusScale n z ≤ (volume S:ℝ) := by
    refine le_trans ?_ h.low
    rw [le_div_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_left hs hg₀.le,
      mul_le_mul_of_nonneg_right hδ hg₀.le,hg₀]
  rw [volume] at he
  push_cast at he
  constructor
  · have : (32:ℝ) ≤ coreSize S := by linarith only [he, hg, h.total]
    exact_mod_cast this
  have : 160*(coreCost S:ℝ) ≤ coreSize S := by
    linarith only [he,h.total,h.square,mul_le_mul_of_nonneg_right hδ hg₀.le,hg₀]
  exact_mod_cast this

lemma distance_rank (hδ : 0 < δ) (hg : 256 ≤ surplusScale n z)
    (h : Regular z (δ/100) S) : ¬ hubs (roots n z δ+1) 1 S := by
  have hr : roots n z (δ/100) ≤ roots n z δ :=
    Nat.floor_mono (rpow_le_rpow_of_exponent_le (by linarith only [hg]) (by linarith only [hδ]))
  intro hh
  apply h.maximum
  apply le_trans hh
  apply card_le_card
  intro i hi
  obtain ⟨hi,hle⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,(Nat.succ_le_succ hr).trans hle⟩

lemma distance_capacity (hδ : δ ≤ 1/16) (hg : 256 ≤ surplusScale n z)
    (h : Regular z (δ/100) S) : roots n z δ ≤ supply (host S) 3 := by
  have h₁ : 1 ≤ surplusScale n z := by linarith
  have h₂ : 0 < surplusScale n z := zero_lt_one.trans_le h₁
  apply Nat.cast_le (α := ℝ) |>.mp
  calc
    _ ≤ (surplusScale n z)^(δ/16) := Nat.floor_le (by positivity)
    _ ≤ √(surplusScale n z) := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le h₁ (by linarith only [hδ])
    _ ≤ surplusScale n z/12 := by
      rw [sqrt_le_left (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hg h₂.le,h₂]
    _ ≤ (1-δ/100)*surplusScale n z/6 := by
      linarith only [mul_le_mul_of_nonneg_right hδ h₂.le,h₂]
    _ ≤ _ := h.heavy

lemma distance_profile (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hz : 0 < z) (hs : z ≤ 1/10000) (hg : 256 ≤ surplusScale n z)
    (ht : 2 ≤ (surplusScale n z)^δ)
    (hl : 4*log (surplusScale n z)+1 ≤ δ*surplusScale n z/2)
    (h : Regular z (δ/100) S) :
    let J := ⌊(1-8*δ)*reach n z⌋₊
    let B := roots n z δ
    2*J+1 < volume S ∧
      shortBound B B J (2*(coreSize S:ℝ)+coreSurplus S)
        ((coreCost S:ℝ)-coreSurplus S) ≤ (surplusScale n z)^(-δ/3) := by
  let J := ⌊(1-8*δ)*reach n z⌋₊
  let B := roots n z δ
  have h₁ : 1 ≤ surplusScale n z := by linarith
  have h₂ := zero_lt_one.trans_le h₁
  have hr : 0 ≤ reach n z :=
    div_nonneg (mul_nonneg (by norm_num) (log_nonneg h₁)) hz.le
  have hJ : (J:ℝ) ≤ (1-8*δ)*(2*log (surplusScale n z)/z) :=
    Nat.floor_le (mul_nonneg (by linarith only [hδ']) hr)
  have hb : (B:ℝ) ≤ (surplusScale n z)^(δ/16) := Nat.floor_le (by positivity)
  obtain ⟨h₃,h₄⟩ := distance_scalar hδ hδ' h₁ ht hz (by linarith only [hs]) hl hb hJ h.low
    (distance_cost S) h.square
  rw [volume] at h₄
  push_cast at h₄
  exact ⟨by exact_mod_cast h₃,h₄⟩

end

end CliqueSubdivisions.Bare
