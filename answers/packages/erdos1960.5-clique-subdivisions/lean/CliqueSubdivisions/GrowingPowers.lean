module

public import CliqueSubdivisions.GrowingBracketDefs

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Pivot Forest Histogram

variable {n D : ℕ} {α β γ ε : ℝ}

def exponent (D : ℕ) (γ : ℝ) (d : ℕ) := 1 + ((γ-1)/(D:ℝ))*d

structure Admissible (D : ℕ) (γ : ℝ) : Prop where
  degree : 0 < (D:ℝ)
  small : γ < 1
  cubic : 0 < exponent D γ 3

lemma Bounds.four (h : Bounds D α) : (4:ℝ) ≤ D := by exact_mod_cast h.degree

lemma Bounds.positive (h : Bounds D α) : (0:ℝ) < D := by linarith only [h.four]

lemma Bounds.first (h : Bounds D α) : α * (2*((D:ℝ)+1)) ≤ 1 :=
  (le_div_iff₀ (by positivity)).mp (le_min_iff.mp h.upper).1

lemma Bounds.second (h : Bounds D α) : α * (512*(D:ℝ)) ≤ D - 3 :=
  (le_div_iff₀ (by have := h.positive; positivity)).mp (le_min_iff.mp h.upper).2

lemma Bounds.tiny (h : Bounds D α) : α ≤ 1/10 := by
  linarith only [h.first,mul_le_mul_of_nonneg_left h.four h.pos.le]

lemma Bounds.lower_gap (h : Bounds D α) : 84*α < exponent D (-α) 3 := by
  have hd := h.positive
  unfold exponent
  push_cast
  field_simp
  linarith only [h.second,mul_le_mul_of_nonneg_left h.four h.pos.le,h.pos]

lemma Bounds.early (h : Bounds D α) : Admissible D (-α) :=
  ⟨h.positive, by linarith only [h.pos], (by have := h.pos; positivity : 0 < 84*α).trans h.lower_gap⟩

lemma Bounds.late (h : Bounds D α) : Admissible D (3*α/2) := by
  have hd := h.positive
  refine ⟨hd,by linarith only [h.tiny],?_⟩
  unfold exponent
  push_cast
  field_simp
  linarith only [h.four,h.pos]

lemma Bounds.small_degree (h : Bounds D α) : exponent D (-α) D < 0 := by
  unfold exponent
  rw [div_mul_cancel₀ _ h.positive.ne']
  linarith only [h.pos]

lemma Bounds.many_lower (h : Bounds D α) : α < exponent D (-α) (D-1) := by
  have hd := h.positive
  unfold exponent
  rw [Nat.cast_sub (show 1 ≤ D by have := h.degree; omega), Nat.cast_one]
  field_simp
  linarith only [h.first,h.pos]

lemma Bounds.many_late (h : Bounds D α) : α < exponent D (3*α/2) D := by
  unfold exponent
  rw [div_mul_cancel₀ _ h.positive.ne']
  linarith only [h.pos]

lemma Bounds.cap (h : Bounds D α) : exponent D (3*α/2) (D+1) < 0 := by
  have hd := h.positive
  unfold exponent
  push_cast
  field_simp
  linarith only [h.first]

lemma Bounds.slope (h : Bounds D α) :
    3*α/2/D*((3:ℕ):ℝ) < -α/D*((2:ℕ):ℝ) + 1/D := by
  have hd := h.positive
  push_cast
  field_simp
  linarith only [h.tiny]

lemma Bounds.rate (h : Bounds D α) :
    (3*α/2/D - -α/D)*((3:ℕ):ℝ) - α*((4:ℕ):ℝ) < 0 := by
  have hd := h.positive
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h.four h.pos.le,h.pos]

lemma location_pos (hn : 0 < n) (D : ℕ) (γ : ℝ) : 0 < location D γ n := by
  unfold location
  positivity

lemma saddle_pos (hn : 0 < n) (D : ℕ) (γ : ℝ) : 0 < saddle D γ n := by
  unfold saddle
  positivity

lemma tilt (hn : 0 < n) (D : ℕ) (γ : ℝ) :
    saddle D γ n * factorD D n = 2 * location D γ n := by
  have hp : (0:ℝ) < n := by positivity
  unfold saddle factorD location
  rw [← Real.rpow_add hp,show (γ-1)/D + 1/D = γ/D by ring]
  ring

lemma power_eq (hn : 0 < n) (D : ℕ) (γ : ℝ) (d : ℕ) :
    (n:ℝ) * saddle D γ n ^ d = (n:ℝ)^exponent D γ d := by
  have hp : (0:ℝ) < n := by positivity
  rw [exponent,Real.rpow_add hp,Real.rpow_one,Real.rpow_mul_natCast hp.le]
  rfl

lemma pow_infty (h : 0 < γ) : Tendsto (fun n : ℕ => (n:ℝ)^γ) atTop atTop :=
  (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop

lemma pow_vanish (h : γ < 0) : Tendsto (fun n : ℕ => (n:ℝ)^γ) atTop (𝓝 0) := by
  simpa only [neg_neg,Function.comp_def] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R := ℝ))

lemma smaller (h : β < γ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^β ≤ (n:ℝ)^γ := by
  filter_upwards [eventually_gt_atTop 0,(pow_infty (sub_pos.mpr h)).eventually
    (eventually_ge_atTop C)] with n hn he
  have hp : (0:ℝ) < n := by positivity
  rw [Real.rpow_sub hp] at he
  exact (le_div_iff₀ (by positivity)).mp he

lemma eventually_pos (D : ℕ) (γ : ℝ) :
    ∀ᶠ n in atTop, 0 < saddle D γ n :=
  (eventually_gt_atTop 0).mono fun _ hn => saddle_pos hn D γ

lemma Admissible.zero (h : Admissible D γ) : Tendsto (saddle D γ) atTop (𝓝 0) :=
  pow_vanish (div_neg_of_neg_of_pos (sub_neg.mpr h.small) h.degree)

lemma Admissible.fast (h : Admissible D γ) :
    Tendsto (fun n : ℕ => (n:ℝ)*saddle D γ n ^ 3 / Real.log n) atTop atTop := by
  have he : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^exponent D γ 3) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(isLittleO_log_rpow_atTop h.cubic).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_pos (Real.log_pos (by exact_mod_cast hn)) (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (show 0 < n by omega)) _)
  apply (tendsto_inv_nhdsGT_zero.comp he).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,inv_div,power_eq hn]

end

end CliqueSubdivisions.GrowingPivot.Bracket
