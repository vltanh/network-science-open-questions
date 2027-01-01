module

public import CliqueSubdivisions.ShortScaleRounding

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Short.Scale

open Real

namespace Scales

variable {g z δ : ℝ} {A N K : ℕ} (h : Scales g z δ)
include h

private lemma loss_upper (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2) :
    (loss ⌊g^(δ/16)⌋₊ A (width g δ):ℝ) ≤ 40*unitScale g^11 := by
  let r := unitScale g
  have hr : 0 < r := h.unit_pos
  have ha' := h.arms_upper ha
  have hw := h.width_upper
  have hd := h.roots_upper
  rw [loss]
  push_cast
  calc
    _ ≤ r * (4*r + 4*r*(4*(2*r^9)) + 2*(2*r^9)) := by gcongr
    _ ≤ 40*r^11 := by
      linarith only [pow_le_pow_right₀ h.unit_one (show 2 ≤ 11 by decide),
        pow_le_pow_right₀ h.unit_one (show 10 ≤ 11 by decide)]

private lemma rare_room (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z) :
    80*unitScale g^11 ≤ (N:ℝ) * rare g z := by
  have hr := h.unit_pos
  rw [rare, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (h.size_bounds hn hn').1
  conv_rhs => rw [← h.unit_eq]
  linarith only [mul_le_mul_of_nonneg_right h.grows (show 0 ≤ unitScale g^15 by positivity),
    show 0 ≤ unitScale g^15 by positivity]

private lemma protect (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2)
    (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z) :
    (A:ℝ) * width g δ * 2 ≤ N * rare g z := by
  have hr := h.unit_pos
  calc
    _ ≤ 4*unitScale g * (2*unitScale g^9) * 2 := by
      have ha₀ := h.arms_upper ha
      have hw := h.width_upper
      gcongr
    _ ≤ 80*unitScale g^11 := by
      linarith only [pow_le_pow_right₀ h.unit_one (show 10 ≤ 11 by decide),
        show 0 ≤ unitScale g^10 by positivity]
    _ ≤ _ := h.rare_room hn hn'

private lemma trial_bound (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2) :
    (trials A (width g δ) (depth g z δ):ℝ) * z ≤ 96*unitScale g^11 := by
  have hr := h.unit_pos
  have hz := h.zpos
  have ha' := h.arms_upper ha
  have hw := h.width_upper
  have hd := h.depth_upper
  rw [trials]
  push_cast
  calc
    _ = (A:ℝ) * (depth g z δ * z) * (4*width g δ) := by ring
    _ ≤ 4*unitScale g * (3*unitScale g) * (4*(2*unitScale g^9)) := by gcongr
    _ = _ := by ring

private lemma room (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2)
    (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z) :
    4*trials A (width g δ) (depth g z δ) + 4 ≤ N := by
  suffices (4*(trials A (width g δ) (depth g z δ):ℝ) + 4)*z ≤ N*z by
    exact_mod_cast le_of_mul_le_mul_right this h.zpos
  refine le_trans ?_ (h.size_bounds hn hn').1
  have hr := h.unit_pos
  conv_rhs => rw [← h.unit_eq]
  linarith only [h.trial_bound ha, h.z_one, one_le_pow₀ h.unit_one (n:=11),
    mul_le_mul_of_nonneg_right h.grows (show 0 ≤ unitScale g^11 by positivity),
    pow_le_pow_right₀ h.unit_one (show 12 ≤ 16 by decide)]

private lemma spend (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z) :
    (N:ℝ) * rare g z ≤ δ*g/64 := by
  have hd := h.pos
  calc
    _ ≤ N * (δ * rate z δ / 64) := mul_le_mul_of_nonneg_left h.rare_bound (Nat.cast_nonneg _)
    _ ≤ N * (δ * (z/2) / 64) := by have := h.rate_bounds.2; gcongr
    _ = δ*((N:ℝ)*z)/128 := by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (h.size_bounds hn hn').2 hd.le]

private lemma reserve (hn' : (N:ℝ) ≤ (1+δ/100)*g/z) (hk : (1-δ/100)*g/2 ≤ K) :
    (N:ℝ) * rate z δ + δ*g/64 ≤ K := by
  have he := (le_div_iff₀ h.zpos).mp hn'
  have hd : 0 ≤ 1-δ/4 := by linarith only [h.small]
  unfold rate
  linarith only [hk, mul_le_mul_of_nonneg_left he hd, mul_pos h.pos h.gpos,
    mul_nonneg (sq_nonneg δ) h.gpos.le]

private lemma bridge_room {c : ℕ}
    (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z)
    (hk' : (K:ℝ) ≤ 3*g) (hc : (c:ℝ) ≤ δ*g/64) :
    (K+c)*bridge z ≤ N := by
  have hkc : (K:ℝ)+c ≤ 4*g := by
    linarith only [hk',hc,h.gpos,mul_le_mul_of_nonneg_right h.small h.gpos.le]
  have he : ((K:ℝ)+c)*bridge z*z ≤ N*z := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul hkc h.bridge_bounds.2
      (mul_nonneg (Nat.cast_nonneg _) h.zpos.le) (by have := h.gpos; positivity)) ?_
    linarith only [(h.size_bounds hn hn').1, h.gpos]
  exact_mod_cast le_of_mul_le_mul_right he h.zpos

lemma budget (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2)
    (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z)
    (hk : (1-δ/100)*g/2 ≤ K) (hk' : (K:ℝ) ≤ 3*g) :
    Budget ⌊g^(δ/16)⌋₊ A N K (width g δ) (depth g z δ) (bridge z)
      (rate z δ) δ (rare g z) := by
  let c := loss ⌊g^(δ/16)⌋₊ A (width g δ)
  have hcost : (c:ℝ)*2 ≤ N*rare g z := by
    unfold c
    linarith only [h.loss_upper ha, h.rare_room hn hn']
  have hc : (c:ℝ) ≤ δ*g/64 := by
    linarith only [hcost, h.spend hn hn', Nat.cast_nonneg (α:=ℝ) c]
  exact ⟨h.width_pos, h.depth_pos, h.bridge_pos, h.pos, by linarith only [h.small],
    h.rate_pos, h.slow, h.rare_nn, h.rare_bound, h.room ha hn hn', hcost,
    h.protect ha hn hn', (add_le_add le_rfl hc).trans (h.reserve hn' hk),
    h.bridge_room hn hn' hk' hc⟩

end Scales

end CliqueSubdivisions.Short.Scale
