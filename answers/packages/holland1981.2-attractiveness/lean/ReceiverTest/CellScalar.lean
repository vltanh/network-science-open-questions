module

public import ReceiverTest.DenseCell

@[expose] public section

namespace ReceiverTest.Dense.Cell

open Finset Score
open scoped Classical

noncomputable section

variable {z r : ℝ}

lemma exp_one : Real.exp 1 ≤ 3 := by
  have h := Real.abs_exp_sub_one_le (show |(1:ℝ)| ≤ 1 by simp)
  rw [abs_one] at h
  linarith [(abs_le.mp h).2]

lemma exp_three (hz : |z| ≤ 1) : Real.exp z ≤ 3 :=
  (Real.exp_le_exp.mpr (abs_le.mp hz).2).trans exp_one

lemma exp_lower_one (hz : |z| ≤ 1) : 1/3 ≤ Real.exp z := by
  have h := exp_three (show |-z| ≤ 1 by simpa using hz)
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)] at h
  linarith

lemma exp_lower_two (hz : |z| ≤ 2) : 1/9 ≤ Real.exp z := by
  have h := exp_lower_one (z := z/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
  have hs := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/3) h
  rw [← Real.exp_add,show z/2+z/2 = z by ring] at hs
  linarith

lemma exp_bound (hz : |z| ≤ 4) : Real.exp z ≤ 81 := by
  calc
    _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (abs_le.mp hz).2
    _ = Real.exp 1 ^ 4 := by simp
    _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos _).le exp_one _
    _ = _ := by norm_num

lemma mvt {f g : ℝ → ℝ} {M : ℝ} (hf : f 0 = 0)
    (h : ∀ y, min 0 z ≤ y → |y| ≤ |z| → HasDerivAt f (g y) y ∧ |g y| ≤ M) :
    |f z| ≤ M*|z| := by
  have hi (y) (hy : y ∈ Set.uIcc 0 z) : HasDerivAt f (g y) y ∧ |g y| ≤ M := by
    refine h y hy.1 ?_
    rw [abs_le]
    rcases Set.mem_uIcc.mp hy with h'|h' <;>
      constructor <;> linarith [le_abs_self z,neg_le_abs z,abs_nonneg z]
  have h' := (convex_uIcc (𝕜 := ℝ) 0 z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := M)
    (fun y hy => (hi y hy).1.hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs];exact (hi y hy).2)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Real.norm_eq_abs,hf,sub_zero] using h'

def R₁ (z : ℝ) := Real.exp z - 1
def R₂ (z : ℝ) := R₁ z - z
def R₃ (z : ℝ) := R₂ z - z^2/2
def R₄ (z : ℝ) := R₃ z - z^3/6

lemma d₁ (z : ℝ) : HasDerivAt R₁ (Real.exp z) z := (Real.hasDerivAt_exp z).sub_const _

lemma d₂ (z : ℝ) : HasDerivAt R₂ (R₁ z) z := (d₁ z).sub (hasDerivAt_id' z)

lemma d₃ (z : ℝ) : HasDerivAt R₃ (R₂ z) z := by
  convert (d₂ z).sub (((hasDerivAt_id' z).pow 2).div_const 2) using 1
  · rfl
  norm_num [R₂]

lemma d₄ (z : ℝ) : HasDerivAt R₄ (R₃ z) z := by
  convert (d₃ z).sub (((hasDerivAt_id' z).pow 3).div_const 6) using 1
  · rfl
  norm_num [R₃]
  ring

lemma remainder₁ (h : |z| ≤ 4) : |R₁ z| ≤ 81*|z| :=
  mvt (by simp [R₁]) fun y _ hy => ⟨d₁ y, by
    rw [abs_of_pos (Real.exp_pos _)]
    exact exp_bound (hy.trans h)⟩

lemma remainder₂ (h : |z| ≤ 4) : |R₂ z| ≤ 81*z^2 := by
  have h' := mvt (z := z) (f := R₂) (g := R₁) (M := 81*|z|) (by simp [R₂,R₁]) fun y _ hy =>
    ⟨d₂ y,(remainder₁ (hy.trans h)).trans (by gcongr)⟩
  rwa [mul_assoc,← sq,sq_abs] at h'

lemma remainder₃ (h : |z| ≤ 4) : |R₃ z| ≤ 81*|z|^3 := by
  have h' := mvt (z := z) (f := R₃) (g := R₂) (M := 81*|z|^2)
    (by simp [R₃,R₂,R₁]) fun y _ hy =>
    ⟨d₃ y,(remainder₂ (hy.trans h)).trans (by
      rw [← sq_abs y]
      gcongr)⟩
  rwa [mul_assoc,← pow_succ] at h'

lemma remainder₄ (h : |z| ≤ 4) : |R₄ z| ≤ 81*|z|^4 := by
  have h' := mvt (z := z) (f := R₄) (g := R₃) (M := 81*|z|^3)
    (by simp [R₄,R₃,R₂,R₁]) fun y _ hy =>
    ⟨d₄ y,(remainder₃ (hy.trans h)).trans (by gcongr)⟩
  rwa [mul_assoc,← pow_succ] at h'

lemma small₁ (hz : |z| ≤ 2*r) (hr : r ≤ 1) : |R₁ z| ≤ 162*r :=
  (remainder₁ (by linarith)).trans (by linarith)

lemma small₂ (hz : |z| ≤ 2*r) (hr : r ≤ 1) : |R₂ z| ≤ 324*r^2 := by
  refine (remainder₂ (by linarith)).trans ?_
  rw [← sq_abs z]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hz 2]

lemma small₃ (hz : |z| ≤ 2*r) (hr : r ≤ 1) : |R₃ z| ≤ 648*r^3 := by
  refine (remainder₃ (by linarith)).trans ?_
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hz 3]

lemma small₄ (hz : |z| ≤ 4*r) (hr : r ≤ 1) : |R₄ z| ≤ 1296*r^2*z^2 := by
  refine (remainder₄ (by linarith)).trans ?_
  calc
    _ = 81*|z|^2*z^2 := by rw [show |z|^4 = |z|^2*|z|^2 by ring,sq_abs];ring
    _ ≤ 81*(4*r)^2*z^2 := by gcongr
    _ = _ := by ring

lemma log_quadratic (hz : 0 ≤ z) :
    |Real.log (1+z) - z| ≤ z^2 := by
  have hz' : 0 < 1+z := by linarith
  have h₁ := Real.log_le_sub_one_of_pos hz'
  have h₂ := Real.one_sub_inv_le_log_of_pos hz'
  have h₃ : (1+z)⁻¹ ≤ 1-z+z^2 := by
    rw [← one_div,div_le_iff₀ hz']
    nlinarith [pow_nonneg hz 3]
  exact abs_le.mpr ⟨by linarith,by linarith [sq_nonneg z]⟩

def logR (z : ℝ) := Real.log (1+z) - z + z^2/2

lemma logR_bound (hz : 1/9 ≤ 1+z) : |logR z| ≤ 9*|z|^3 := by
  rw [show (3:ℕ) = 2+1 by decide,pow_succ,← mul_assoc]
  refine mvt (g := fun y => y^2/(1+y)) (by simp [logR]) ?_
  intro y h₀ hy
  have hd : 1/9 ≤ 1+y := by
    have h : -(8/9:ℝ) ≤ min 0 z := le_min (by norm_num) (by linarith)
    linarith
  have hp : 0 < 1+y := by linarith
  constructor
  · have hlog := ((hasDerivAt_id' y).const_add (1:ℝ)).log hp.ne'
    convert (hlog.sub (hasDerivAt_id' y)).add (((hasDerivAt_id' y).pow 2).div_const 2) using 1
    · rfl
    norm_num
    field_simp
    ring
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le),div_le_iff₀ hp,← sq_abs y]
  have h := mul_le_mul_of_nonneg_left hd (sq_nonneg |z|)
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hy 2]

end

end ReceiverTest.Dense.Cell
