module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Cast

/-! Normalizing the finite interpolation and survival sums by the number of pairs. -/

@[expose] public section
noncomputable section

namespace SparseColours.RepeatMean

open Real (sqrt)

variable {n r Γ : ℕ} {a b c v μ W D f g w : ℝ}

private lemma pair_count (hn : 2 ≤ n) : (n:ℝ)^2 ≤ 4 * (n.choose 2:ℝ) := by
  rw [Nat.cast_choose_two]
  nlinarith only [show 2 ≤ (n:ℝ) by exact_mod_cast hn]

private lemma roots (hn : 2 ≤ n) (r : ℕ) :
    let d := sqrt (((r:ℝ)+1)/n)
    1/(n:ℝ) ≤ d ∧ 1/sqrt n ≤ d ∧ sqrt n * sqrt r ≤ n*d := by
  intro d
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 1/sqrt n ≤ d := by
    unfold d
    rw [Real.sqrt_div (by positivity)]
    exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr (by linarith)) (by positivity)
  refine ⟨(one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith only [hn']⟩)).trans h₁,h₁,?_⟩
  refine (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)))
    (Real.sqrt_nonneg _)).trans_eq ?_
  unfold d
  rw [Real.sqrt_div (by positivity),← mul_div_assoc,eq_div_iff (by positivity)]
  rw [mul_right_comm,Real.mul_self_sqrt (by positivity)]

private lemma interpolation_scale (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (r Γ : ℕ) :
    let L := ((Γ*n:ℕ):ℝ)
    let d := sqrt (((r:ℝ)+1)/n)
    L^2 * (2*(c/sqrt n) + a/n) + L * (b * sqrt L * sqrt r) ≤
      ((Γ:ℝ)^2 * (2*c+a) + Γ*b*sqrt Γ) * ((n:ℝ)^2 * d) := by
  intro L d
  obtain ⟨h₁,h₂,h₃⟩ := roots hn r
  have h₄ : 2*(c/sqrt n) + a/n ≤ (2*c+a)*d := by
    rw [div_eq_mul_one_div c,div_eq_mul_one_div a]
    linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ hc.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₄ (sq_nonneg L)) le_rfl).trans ?_
  unfold L
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ (Γ:ℝ)*n*b*sqrt Γ by positivity)]

private lemma second_order (hn : 2 ≤ n) (hμ : 0 ≤ μ) (hΓ : μ ≤ Γ*(n:ℝ))
    (hW : 0 ≤ W) (hv : W ≤ v*n) :
    |(W + μ^2 - μ)/2 - (n.choose 2:ℝ) * (μ/n)^2| ≤
      (v + (Γ:ℝ)^2 + Γ) * n := by
  have hp : 0 < (n:ℝ) := by positivity
  have hx : (n.choose 2:ℝ) * (μ/n)^2 = μ^2/2 - μ^2/n/2 := by
    rw [Nat.cast_choose_two]
    field_simp
  have hy : μ^2 / n ≤ (Γ:ℝ)^2 * n := by
    rw [div_le_iff₀ hp]
    exact (pow_le_pow_left₀ hμ hΓ 2).trans_eq (by ring)
  rw [hx,abs_le]
  constructor <;> linarith only [hW,hv,hμ,hΓ,hy,show 0 ≤ μ^2/n by positivity]

/-- A constant for the finite-size error after normalizing by the pair count. -/
def meanConstant (Γ : ℕ) (a b c v : ℝ) :=
  4 * ((Γ:ℝ)^2 * (2*c+a) + Γ*b*sqrt Γ + v + (Γ:ℝ)^2 + Γ) + 3*a

lemma normalize (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hv : 0 < v)
    (hμ : 0 ≤ μ) (hΓ : μ ≤ Γ*(n:ℝ)) (hW : 0 ≤ W) (hV : W ≤ v*n)
    (hf : |D - f| ≤ a/n) (hg : |μ - g| ≤ a/n)
    (hw : |(W + μ^2 - μ)/2 - w| ≤ (n.choose 2:ℝ) * (a/n))
    (hi : let L := ((Γ*n:ℕ):ℝ)
      |(n.choose 2:ℝ) * (f - g) - w| ≤ L^2 * (2*(c/sqrt n) + a/n) + L * (b*sqrt L*sqrt r)) :
    |D - μ - (μ/n)^2| ≤ meanConstant Γ a b c v * sqrt (((r:ℝ)+1)/n) := by
  let N : ℝ := n.choose 2
  let d := sqrt (((r:ℝ)+1)/n)
  let M := (Γ:ℝ)^2 * (2*c+a) + Γ*b*sqrt Γ
  let K := v + (Γ:ℝ)^2 + Γ
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hd : 0 < d := by unfold d; positivity
  have h₁ : (n:ℝ)^2 * d ≤ 4*N*d := mul_le_mul_of_nonneg_right (pair_count hn) hd.le
  have h₂ : (n:ℝ) ≤ 4*N*d := by
    have hx := mul_le_mul_of_nonneg_left (roots hn r).1 (sq_nonneg (n:ℝ))
    have hy : (n:ℝ)^2 * (1/n) = n := by field_simp
    rw [hy] at hx
    exact hx.trans h₁
  have h₃ : a/n ≤ a*d := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (roots hn r).1 ha.le
  have e₁ : |N * (f-g) - w| ≤ M * (4*N*d) :=
    (hi.trans (interpolation_scale hn ha hb hc r Γ)).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have e₂ : |(W + μ^2 - μ)/2 - N*(μ/n)^2| ≤ K * (4*N*d) :=
    (second_order hn hμ hΓ hW hV).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have e₃ : |(W + μ^2 - μ)/2 - w| ≤ N*(a*d) :=
    hw.trans (mul_le_mul_of_nonneg_left h₃ hN.le)
  have e₄ : |N*(D-f)| ≤ N*(a*d) := by
    rw [abs_mul,abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left (hf.trans h₃) hN.le
  have e₅ : |N*(μ-g)| ≤ N*(a*d) := by
    rw [abs_mul,abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left (hg.trans h₃) hN.le
  have hcst : meanConstant Γ a b c v = 4*(M+K) + 3*a := by
    unfold meanConstant M K
    ring
  apply le_of_mul_le_mul_left _ hN
  rw [hcst,← abs_of_pos hN,← abs_mul,abs_of_pos hN,abs_le]
  change -(N*((4*(M+K)+3*a)*d)) ≤ _ ∧ _ ≤ N*((4*(M+K)+3*a)*d)
  constructor <;> linarith only [abs_le.mp e₁,abs_le.mp e₂,abs_le.mp e₃,
    abs_le.mp e₄,abs_le.mp e₅]

end SparseColours.RepeatMean
