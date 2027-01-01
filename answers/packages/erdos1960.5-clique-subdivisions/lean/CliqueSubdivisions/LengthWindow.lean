module

public import CliqueSubdivisions.LengthCapture
public import CliqueSubdivisions.GrowingScaleStep

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace GrowingPivot.Length


open Bare GrowingPivot.Bracket Pivot

variable {n D R b : ℕ} {α β δ ε : ℝ} {m : Fin (n.choose 2)} {S : EdgeSet n}

variable {z : ℝ}

lemma volume_ratio (hδ : δ ≤ 1/16) (hz : 0 < z) (hg : 24 ≤ surplusScale n z)
    (hr : Regular z (δ/100) S) :
    2 ≤ coreSurplus S ∧ 2*(coreSize S:ℝ)+coreSurplus S ≤ 24/z*coreSurplus S := by
  have hu : supply (host S) 3 ≤ coreSurplus S := by
    rw [supply,card_filter,coreSurplus]
    refine sum_le_sum fun x _ => ?_
    split <;> omega
  have hu' : surplusScale n z ≤ 12*(coreSurplus S:ℝ) := by
    have h₁ : (supply (host S) 3:ℝ) ≤ coreSurplus S := by exact_mod_cast hu
    linarith only [h₁,hr.heavy,mul_le_mul_of_nonneg_right hδ
      (show 0 ≤ surplusScale n z by linarith only [hg]),hg]
  refine ⟨by exact_mod_cast (show (2:ℝ) ≤ coreSurplus S by linarith only [hu',hg]),?_⟩
  have hv : 2*(coreSize S:ℝ)+coreSurplus S = volume S := by unfold volume; push_cast; rfl
  rw [hv,div_mul_eq_mul_div]
  refine hr.high.trans (div_le_div_of_nonneg_right ?_ hz.le)
  linarith only [hu',mul_le_mul_of_nonneg_right hδ
    (show 0 ≤ surplusScale n z by linarith only [hg]),hg]

lemma lower_exponent (h : Bounds D α) (hδ : δ ≤ 1/16)
    (hα : α*32*(D:ℝ) ≤ (D-3)*δ) :
    24*α ≤ exponent D (-α) 3 * δ := by
  have hp := h.positive
  unfold exponent
  push_cast
  field_simp
  linarith only [hα,mul_le_mul_of_nonneg_left hδ h.pos.le,
    mul_le_mul_of_nonneg_left h.four h.pos.le,h.pos]

lemma upper_ratio (h : Bounds D α) (hn : 0 < n) :
    saddle D (3*α/2) n ≤ (n:ℝ)^α * saddle D (-α) n := by
  have hp : (0:ℝ) < n := by positivity
  have hD := h.positive
  unfold saddle
  rw [← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h.four h.pos.le,h.pos]

lemma span_bound (h : Bounds D α) (hn : 0 < n) :
    ((steps n D (start D α n) (finish D α n)).card:ℝ) ≤
      n*((n:ℝ)^α * saddle D (-α) n)/2 := by
  have hp : (0:ℝ) < n := by positivity
  have hf := Forest.factor_pos hn D
  have he : finish D α n * width n D = (n:ℝ) * saddle D (3*α/2) n/2 := by
    rw [width, Real.rpow_sub hp,Real.rpow_one]
    change finish D α n * (n/Forest.factorD D n) = _
    rw [finish,show location D (3*α/2) n = saddle D (3*α/2) n * Forest.factorD D n/2 by
      rw [tilt hn]; ring]
    field_simp
  refine (span hn (location_pos hn D _) (location_pos hn D _)).trans ?_
  rw [finish] at he
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (upper_ratio h hn) hp.le)
    (by norm_num)

lemma scale_sqrt (h : Bounds D α) (h₀ : 0 < δ) (hδ : δ ≤ 1/16)
    (hα : α*32*(D:ℝ) ≤ (D-3)*δ) (hn : 0 < n) (hz : saddle D (-α) n ≤ z) :
    Real.sqrt (32 * (surplusScale n z)^(-δ/3)) ≤ 6/((n:ℝ)^α)^4 := by
  have hp : (0:ℝ) < n := by positivity
  have ha : 0 < saddle D (-α) n := saddle_pos hn D _
  have hg : (n:ℝ)^exponent D (-α) 3 ≤ surplusScale n z := by
    rw [← power_eq hn,surplusScale]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hz _) hp.le
  have ht : ((n:ℝ)^α)^8 ≤ (surplusScale n z)^(δ/3) := by
    rw [← Real.rpow_mul_natCast hp.le]
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hg (by positivity : 0 ≤ δ/3))
    rw [← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    push_cast
    linarith only [lower_exponent h hδ hα]
  have hg₀ : 0 ≤ surplusScale n z := le_trans (by positivity) hg
  rw [neg_div,Real.rpow_neg hg₀,← div_eq_mul_inv,Real.sqrt_le_iff,div_pow,
    ← pow_mul]
  refine ⟨by positivity,?_⟩
  rw [show 4*2=8 by decide]
  exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) ht

end GrowingPivot.Length
end CliqueSubdivisions
