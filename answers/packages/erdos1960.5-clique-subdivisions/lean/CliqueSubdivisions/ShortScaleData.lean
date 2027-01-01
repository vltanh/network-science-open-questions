module

public import CliqueSubdivisions.ShortBudget

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Short.Scale

open Real

/-- The scale g is the cubic surplus parameter. -/
def unitScale (g : ℝ) := g^(1/16:ℝ)
def rate (z δ : ℝ) := (1-δ/4)*z/2
def rare (g z : ℝ) := z / (unitScale g)^4
def width (g δ : ℝ) := ⌈g^(1/2+δ)⌉₊
def depth (g z δ : ℝ) := ⌈(1+9*δ)*log g/z⌉₊
def bridge (z : ℝ) := ⌊1/(100*z)⌋₊

/-- Conditions on the scales alone, independent of the graph profile. -/
structure Scales (g z δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/16
  zpos : 0 < z
  tiny : z ≤ δ/16
  one : 1 ≤ g
  grows : 1024 ≤ unitScale g
  noise : 256/δ ≤ (unitScale g)^4
  slack : 60000 ≤ g^(δ/6)
  late : 1 ≤ δ * log g
  early : log g ≤ unitScale g

variable {g z δ : ℝ}

lemma eventually_scales {g z : ℕ → ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/16)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto g atTop atTop) :
    ∀ᶠ n in atTop, Scales (g n) (z n) δ := by
  have ht : Tendsto (fun n => unitScale (g n)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp hg
  have hp := (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp ht
  have hl := (tendsto_log_atTop.comp hg).const_mul_atTop hd
  have hm := (tendsto_rpow_atTop (by positivity : 0 < δ/6)).comp hg
  have hq : Tendsto (fun n => log (g n) / unitScale (g n)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).tendsto_div_nhds_zero.comp hg
  filter_upwards [hz, hs.eventually_le_const (by positivity : 0 < δ/16),
    hg.eventually (eventually_ge_atTop 1), ht.eventually (eventually_ge_atTop 1024),
    hp.eventually (eventually_ge_atTop (256/δ)), hm.eventually (eventually_ge_atTop 60000),
    hl.eventually (eventually_ge_atTop 1), hq.eventually_le_const zero_lt_one]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨hd, hd', h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    (div_le_one (by linarith only [h₄] : 0 < unitScale (g n))).mp h₈⟩

namespace Scales

variable (h : Scales g z δ)
include h

lemma gpos : 0 < g := zero_lt_one.trans_le h.one
lemma unit_one : 1 ≤ unitScale g := by linarith only [h.grows]
lemma unit_pos : 0 < unitScale g := zero_lt_one.trans_le h.unit_one
lemma z_one : z ≤ 1 := by linarith only [h.tiny, h.small]

lemma log_one : 1 ≤ log g := by
  have h₁ := mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith only [h.small]) (log_nonneg h.one)
  linarith only [h.late,h₁]

lemma unit_pow (k : ℕ) : unitScale g ^ k = g^((k:ℝ)/16) := by
  rw [unitScale, ← rpow_mul_natCast h.gpos.le]
  ring_nf

lemma unit_eq : unitScale g ^ 16 = g := by
  rw [h.unit_pow]; norm_num

lemma rate_bounds : z/4 ≤ rate z δ ∧ rate z δ ≤ z/2 := by
  unfold rate
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h.small h.zpos.le,
    mul_pos h.pos h.zpos, h.zpos]

lemma rate_pos : 0 < rate z δ := (by linarith only [h.zpos,h.rate_bounds.1])

lemma slow : rate z δ ≤ δ/8 := by linarith only [h.rate_bounds.2,h.tiny,h.pos]

lemma rare_nn : 0 ≤ rare g z := div_nonneg h.zpos.le (by positivity)

lemma rare_bound : rare g z ≤ δ * rate z δ / 64 := by
  have ht := h.unit_pos
  have hr := (div_le_iff₀ h.pos).mp h.noise
  rw [rare, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hr h.rate_pos.le, h.rate_bounds.1]

end Scales

end CliqueSubdivisions.Short.Scale
