module

public import CliqueSubdivisions.GrowingRegularTail

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket.Window

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Bare Pivot Forest Histogram

variable {n D d : ℕ} {α β γ δ ε z : ℝ}

/-- The locations used for the prefix observations extend past both ends of the bracket. -/
def leftShift (D : ℕ) (α : ℝ) := -α-α/D

def rightShift (α : ℝ) := 13*α/8

def fourth (D : ℕ) (α : ℝ) :=
  (exponent D (rightShift α) 4 + exponent D (-α) 3)/2

lemma shift_gap (h : Bounds D α) :
    leftShift D α < -α ∧ 3*α/2 < rightShift α := by
  exact ⟨sub_lt_self _ (div_pos h.pos h.positive),by unfold rightShift;linarith only [h.pos]⟩

lemma left_admissible (h : Bounds D α) : Admissible D (leftShift D α) := by
  have hd := h.positive
  have h₁ : α/D ≤ α := div_le_self h.pos.le (by linarith only [h.four])
  have h₂ : -2*α ≤ leftShift D α := by unfold leftShift;linarith only [h₁]
  refine ⟨hd,by linarith only [(shift_gap h).1,h.pos],?_⟩
  unfold exponent
  push_cast
  field_simp
  linarith only [h₂,h.four,h.tiny]

lemma left_few (h : Bounds D α) : exponent D (leftShift D α) D < 0 := by
  unfold exponent
  rw [div_mul_cancel₀ _ h.positive.ne']
  linarith only [(shift_gap h).1,h.pos]

lemma left_many (h : Bounds D α) : α < exponent D (leftShift D α) (D-1) := by
  have hd := h.positive
  have h₁ : α/D * (D-1:ℝ) ≤ α := by
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
      (div_nonneg h.pos.le hd.le)).trans_eq ?_
    exact div_mul_cancel₀ _ hd.ne'
  have h₂ : -α*D ≤ leftShift D α * (D-1:ℝ) := by unfold leftShift;linarith only [h₁]
  unfold exponent
  rw [Nat.cast_sub (show 1 ≤ D by have := h.degree;omega),Nat.cast_one]
  field_simp
  linarith only [h.first,h₂,h.pos]

lemma right_admissible (h : Bounds D α) : Admissible D (rightShift α) := by
  have hd := h.positive
  refine ⟨hd,by unfold rightShift;linarith only [h.tiny],?_⟩
  unfold exponent rightShift
  push_cast
  field_simp
  linarith only [h.four,h.pos]

lemma right_cap (h : Bounds D α) : exponent D (rightShift α) (D+1) < 0 := by
  have hd := h.positive
  unfold exponent rightShift
  push_cast
  field_simp
  linarith only [h.first]

lemma right_degree (h : Bounds D α) : exponent D (rightShift α) D < 7*α/4 := by
  unfold exponent rightShift
  rw [div_mul_cancel₀ _ h.positive.ne']
  linarith only [h.pos]

lemma fourth_gap (h : Bounds D α) :
    exponent D (rightShift α) 4 < fourth D α ∧ fourth D α < exponent D (-α) 3 := by
  have hd := h.positive
  have he : exponent D (rightShift α) 4 < exponent D (-α) 3 := by
    unfold exponent rightShift
    push_cast
    field_simp
    linarith only [h.tiny]
  unfold fourth
  constructor <;> linarith only [he]

lemma root_exponent (h : Bounds D α) (hδ' : δ ≤ 1/16) (hα : α*32*(D:ℝ) ≤ (D-3)*δ) :
    7*α/4 ≤ exponent D (-α) 3 * (δ/16) := by
  have hd := h.positive
  have ht := mul_le_mul_of_nonneg_left
    (show 3*δ ≤ 4*(D:ℝ) by linarith only [hδ',h.four]) h.pos.le
  unfold exponent
  push_cast
  field_simp
  linarith only [ht,hα]

lemma location_gap (h : Bounds D α) :
    ∀ᶠ n in atTop, 2*location D (leftShift D α) n ≤ start D α n ∧
      2*finish D α n ≤ location D (rightShift α) n := by
  filter_upwards [smaller (div_lt_div_of_pos_right (shift_gap h).1 h.positive) 2,
    smaller (div_lt_div_of_pos_right (shift_gap h).2 h.positive) 2] with n h₁ h₂
  unfold start finish location
  constructor <;> linarith only [h₁,h₂]

/-- Uniform room for the endpoint observations at every tilt in the window. -/
structure Room (n D : ℕ) (α δ z : ℝ) : Prop where
  positive : 0 < surplusScale n z
  rank : D ≤ roots n z (δ/100)
  upper : (n:ℝ)^(7*α/4) ≤ (surplusScale n z)^(δ/16)
  size : (targets α n:ℝ) ≤ surplusScale n z/12
  cutoff : targets α n ≤ roots n z δ
  cost : (D:ℝ)^2 * (n:ℝ)^fourth D α ≤ δ*surplusScale n z/1200

lemma room (h : Bounds D α) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hα : α*32*(D:ℝ) ≤ (D-3)*δ) :
    ∀ᶠ n in atTop, ∀ z : ℝ, saddle D (-α) n ≤ z → Room n D α δ z := by
  have he := h.early.cubic
  have h₁ : α < exponent D (-α) 3 := by linarith only [h.pos,h.lower_gap]
  have hg := pow_infty (show 0 < exponent D (-α) 3 * (δ/100/16) by positivity)
  filter_upwards [eventually_gt_atTop 0,hg.eventually (eventually_ge_atTop (D:ℝ)),
    smaller h₁ 12,smaller (fourth_gap h).2 (1200*D^2/δ)] with n hn hm ht hf
  intro z hz
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : (n:ℝ)^exponent D (-α) 3 ≤ surplusScale n z := by
    rw [← power_eq hn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (saddle_pos hn _ _).le hz _)
      (Nat.cast_nonneg _)
  have hu : (n:ℝ)^(7*α/4) ≤ (surplusScale n z)^(δ/16) := by
    refine (Real.rpow_le_rpow_of_exponent_le hn' (root_exponent h hδ' hα)).trans ?_
    rw [Real.rpow_mul (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow (by positivity) hl (by positivity)
  refine ⟨lt_of_lt_of_le (by positivity) hl,?_,hu,?_,?_,?_⟩
  · apply Nat.le_floor
    apply le_trans hm
    rw [Real.rpow_mul (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow (by positivity) hl (by positivity)
  · exact (targets_le _ _).trans (by linarith only [ht,hl])
  · apply Nat.le_floor
    exact (targets_le _ _).trans
      ((Real.rpow_le_rpow_of_exponent_le hn' (show α ≤ 7*α/4 by linarith only [h.pos])).trans hu)
  · rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at hf
    linarith only [hf,mul_le_mul_of_nonneg_right hl hδ.le]

end

end CliqueSubdivisions.GrowingPivot.Bracket.Window
