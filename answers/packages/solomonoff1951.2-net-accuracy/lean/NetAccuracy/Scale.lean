module

public import NetAccuracy.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale a prefix cutoff by the degree cap. -/

public section

namespace NetAccuracy

open Filter Topology

/-- The asymptotic index starts at population two. -/
@[expose] noncomputable def size (i : ℕ) : ℝ := ((i+1 : ℕ) : ℝ) + 1

lemma size_pos (i : ℕ) : 0 < size i := by unfold size; positivity

lemma size_top : Tendsto size atTop atTop := by
  have h : Tendsto (fun i : ℕ => ((i+2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 2).mpr tendsto_natCast_atTop_atTop
  apply h.congr'
  apply Eventually.of_forall
  intro i
  change ((i+1+1 : ℕ) : ℝ) = _
  rw [Nat.cast_add, Nat.cast_one]
  rfl

lemma avoid_top : Tendsto (fun i : ℕ => avoid (i+1)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (size_top.const_div_atTop 1)
  rw [sub_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro i
  dsimp only [size, avoid]
  field_simp
  ring

variable {B : ℕ → ℕ} {x a r : ℝ}

lemma choose_margin (ha : 1 < a) (hx : 0 < x) (hr : 0 < r) (hxr : x < r)
    (he : r = 1 - Real.exp (-a*r)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (1+2*δ)*x < 1-Real.exp (-(a-δ)*x) := by
  have hh := ratio (show 0 < a by linarith) hx hxr
  rw [← he, mul_comm x] at hh
  have hp := (mul_lt_mul_iff_right₀ hr).mp hh
  have ht : ∀ᶠ δ : ℝ in 𝓝 0,
      δ < 1 ∧ (1+2*δ)*x < 1-Real.exp (-(a-δ)*x) := by
    have hf : Continuous (fun δ : ℝ => (1+2*δ)*x) := by fun_prop
    have hg : Continuous (fun δ : ℝ => 1-Real.exp (-(a-δ)*x)) := by fun_prop
    have hm := (hf.tendsto 0).eventually_lt (hg.tendsto 0) (by simpa using hp)
    exact (tendsto_id.eventually_lt_const zero_lt_one).and hm
  exact ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists

lemma choose_factor (x a : ℝ) {b δ : ℝ} (hb : b < x) :
    ∃ c : ℕ, 0 < c ∧ b < x * (1 - 2*a/(δ^3*c)) := by
  have ht : Tendsto (fun c : ℕ => (2*a / δ^3) / c) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).const_mul x
  simp only [sub_zero, mul_one] at h
  obtain ⟨c,hc,hc'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (h.eventually_const_lt hb)).exists
  refine ⟨c, hc, ?_⟩
  simpa only [div_div_eq_mul_div, div_mul_eq_div_div] using hc'

/-- Prefix cutoff used for the finite lower bound. -/
@[expose] def cut (B : ℕ → ℕ) (c i : ℕ) := c * (B i + 1) + 1

lemma cut_big (B : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (i : ℕ) : 2 ≤ cut B c i :=
  Nat.succ_le_succ (Nat.mul_pos hc (Nat.succ_pos _))

lemma cap_limit (c : ℕ)
    (hcap : Tendsto (fun i => ((B i : ℝ)+1)^2 / size i) atTop (𝓝 0)) :
    Tendsto (fun i => (cut B c i : ℝ)^2 / size i) atTop (𝓝 0) := by
  have h := hcap.const_mul (((c : ℝ)+1)^2)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro i
    exact div_nonneg (sq_nonneg _) (size_pos _).le
  intro i
  dsimp only [cut]
  rw [← mul_div_assoc, ← mul_pow]
  apply div_le_div_of_nonneg_right _ (size_pos i).le
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (B i)]

lemma cut_limit {k : ℕ → ℕ}
    (h : Tendsto (fun i => (k i : ℝ)^2 / size i) atTop (𝓝 0)) :
    Tendsto (fun i => ((2*k i : ℕ) : ℝ) / size i) atTop (𝓝 0) := by
  have hu := h.const_mul 2
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) (size_pos _).le
  intro i
  dsimp
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (size_pos i).le
  exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 2 ≠ 0) (k i)))

lemma collision_limit {k : ℕ → ℕ}
    (h : Tendsto (fun i => (k i : ℝ)^2 / size i) atTop (𝓝 0)) :
    Tendsto (fun i => (2*k i : ℝ)*(2*k i + 1)/(2*size i)) atTop (𝓝 0) := by
  have hh := ((h.const_mul 2).add ((cut_limit h).div_const 2))
  norm_num at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro i
  push_cast
  ring

end NetAccuracy
