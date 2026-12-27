module

public import PairedConcor.Balanced
public import Mathlib.Tactic.FinCases

@[expose] public section
open Finset Filter Topology
open scoped Matrix
noncomputable section

namespace PairedConcor

private def b : Fin 4 → ℝ := ![1,1,-1,-1]
private def c : Fin 4 → ℝ := ![1,-1,-1,1]

private lemma signs_b : Signs b := by intro i; fin_cases i <;> norm_num [b]

private lemma balanced_b : ∑ i, b i = 0 := by norm_num [b, Fin.sum_univ_four]

private lemma rank_one (v : Fin 4 → ℝ) : (pattern v).PosSemidef := by
  let Z := Matrix.of fun (_ : Unit) j => v j
  have he : pattern v = Zᴴ * Z := by
    ext i j
    simp [Matrix.mul_apply, pattern, Z]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self Z

private def attains (d r : ℝ) : Prop :=
  ∃ R : Matrix (Fin 4) (Fin 4) ℝ, Corr R ∧ Valid R ∧
    (∀ i j, d ≤ b i * b j * R i j) ∧ b 0*b 1*pearson R 0 1 = r

private lemma pearson_pair (A : Matrix (Fin 4) (Fin 4) ℝ) (hv : Valid A)
    {u v : ℝ} (hc : cross (center A) 0 1 = u)
    (h₀ : cross (center A) 0 0 = v) (h₁ : cross (center A) 1 1 = v) :
    b 0*b 1*pearson A 0 1 = u/v := by
  have hp : 0 ≤ v := h₀ ▸ (show 0 ≤ cross (center A) 0 0 from (hv 0).le)
  rw [pearson, cosine, Matrix.of_apply, mass, mass, hc, h₀, h₁, Real.mul_self_sqrt hp]
  simp [b]

private lemma first_branch {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    attains d (2*d / (1+d^2)) := by
  let A := ((1+d)/2) • pattern b + ((1-d)/2) • pattern c
  have h : Corr A := by
    refine ⟨((rank_one b).smul (by positivity : 0 ≤ (1+d)/2)).add
      ((rank_one c).smul (by linarith : 0 ≤ (1-d)/2)), ?_⟩
    intro i
    fin_cases i <;> norm_num [A, pattern, b,c] <;> ring
  have hl : ∀ i j, d ≤ b i * b j * A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, pattern, b,c] <;> linarith
  have hv := valid_of_signed balanced_b hd hl
  refine ⟨A,h,hv,hl,?_⟩
  calc
    _ = (2*d*2)/((1+d^2)*2) := by
      apply pearson_pair A hv <;> rw [cross_center] <;>
        norm_num [A, pattern, cross, Fin.sum_univ_four, b,c] <;> ring
    _ = _ := by rw [mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma second_branch {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    attains d ((7*d^2+10*d-1)/(11*d^2+2*d+3)) := by
  let A := d • pattern b + (1-d) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have h : Corr A := by
    refine ⟨((rank_one b).smul hd.le).add
      (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hu)), ?_⟩
    intro i
    fin_cases i <;> norm_num [A, pattern, b]
  have hl : ∀ i j, d ≤ b i * b j * A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, pattern, Matrix.one_apply, b] <;> linarith
  have hv := valid_of_signed balanced_b hd hl
  refine ⟨A,h,hv,hl,?_⟩
  calc
    _ = ((7*d^2+10*d-1)/4)/((11*d^2+2*d+3)/4) := by
      apply pearson_pair A hv <;> rw [cross_center] <;>
        norm_num [A, pattern, Matrix.one_apply, cross, Fin.sum_univ_four, b] <;> ring
    _ = _ := by rw [div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]

/-- The balanced envelope is attained in order four throughout the
stated range. See `thm:sharp`. -/
theorem balanced_sharp {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    ∃ (R : Matrix (Fin 4) (Fin 4) ℝ) (s : Fin 4 → ℝ),
      Corr R ∧ Valid R ∧ Signs s ∧ (∑ i, s i = 0) ∧
      (∀ i j, d ≤ s i * s j * R i j) ∧ s 0 * s 1 * pearson R 0 1 = balancedFloor d := by
  have he : attains d (balancedFloor d) := by
    unfold balancedFloor
    rcases le_total (2*d/(1+d^2)) ((7*d^2+10*d-1)/(11*d^2+2*d+3)) with h | h
    · rw [min_eq_left h]
      exact first_branch hd hu
    · rw [min_eq_right h]
      exact second_branch hd hu
  obtain ⟨R,h,hv,hl,he⟩ := he
  exact ⟨R,b,h,hv,signs_b,balanced_b,hl,he⟩

/-- Below the cutoff, a Pearson step can decrease the signed minimum.
See `cor:obstruction`. -/
theorem balanced_obstruction {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    (hg : 11*d^2 + 6*d - 1 < 0) :
    ∃ (R : Matrix (Fin 4) (Fin 4) ℝ) (s : Fin 4 → ℝ),
      Corr R ∧ Valid R ∧ Signs s ∧ (∑ i, s i = 0) ∧
      (∀ i j, d ≤ s i * s j * R i j) ∧ s 0 * s 1 * pearson R 0 1 < d := by
  obtain ⟨R,h,hv,hl,he⟩ := second_branch hd hu
  refine ⟨R,b,h,hv,signs_b,balanced_b,hl,?_⟩
  rw [he, div_lt_iff₀ (by positivity)]
  have hq : 0 < 1-d := by nlinarith
  linarith only [mul_neg_of_pos_of_neg hq hg]

end PairedConcor
