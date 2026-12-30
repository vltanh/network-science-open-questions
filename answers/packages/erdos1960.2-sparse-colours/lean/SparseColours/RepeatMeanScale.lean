module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Cast

/-! Normalizing the finite interpolation and survival sums by the number of pairs. -/

@[expose] public section
noncomputable section

namespace SparseColours.RepeatMean

open Real (sqrt)

variable {n r Γ : ℕ} {a b c v μ W D H f g w : ℝ}

private lemma pair_count (hn : 2 ≤ n) : (n:ℝ)^2 ≤ 4 * (n.choose 2:ℝ) := by
  rw [Nat.cast_choose_two]
  nlinarith only [show 2 ≤ (n:ℝ) by exact_mod_cast hn]

private lemma loss_scale (hn : 2 ≤ n) (hb : 0 < b) (r Γ : ℕ) :
    let L := ((Γ*n:ℕ):ℝ)
    L * (b * sqrt L * sqrt r) ≤ 4 * (Γ*b*sqrt Γ) * (n.choose 2:ℝ) * sqrt ((r:ℝ)/n) := by
  intro L
  have hs : sqrt n * sqrt r = n * sqrt ((r:ℝ)/n) := by
    rw [Real.sqrt_div (by positivity),← mul_div_assoc,eq_div_iff (by positivity)]
    rw [mul_right_comm,Real.mul_self_sqrt (by positivity)]
  unfold L
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
  calc
    _ = ((Γ:ℝ)*b*sqrt Γ) * n * (sqrt n * sqrt r) := by ring
    _ = ((Γ:ℝ)*b*sqrt Γ) * (n:ℝ)^2 * sqrt ((r:ℝ)/n) := by rw [hs]; ring
    _ ≤ _ := by
      rw [show 4 * ((Γ:ℝ)*b*sqrt Γ) * (n.choose 2:ℝ) =
        ((Γ:ℝ)*b*sqrt Γ) * (4 * (n.choose 2:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pair_count hn) (by positivity)) (Real.sqrt_nonneg _)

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

/-- A common constant for the interpolation error and the one-sided loss. -/
def meanConstant (Γ : ℕ) (a b c v : ℝ) :=
  4 * (c + Γ*b*sqrt Γ + v + (Γ:ℝ)^2 + Γ) + 3*a

lemma normalize (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hv : 0 < v)
    (hμ : 0 ≤ μ) (hΓ : μ ≤ Γ*(n:ℝ)) (hW : 0 ≤ W) (hV : W ≤ v*n)
    (hf : |D - f| ≤ a/n) (hg : |μ - g| ≤ a/n)
    (hw : |(W + μ^2 - μ)/2 - w| ≤ (n.choose 2:ℝ) * (a/n))
    (h₀ : 0 ≤ H) (hH : let L := ((Γ*n:ℕ):ℝ)
      H ≤ L * (b * sqrt L * sqrt r))
    (hi : |(n.choose 2:ℝ) * (f-g) - w + H| ≤ c*n) :
    let C := meanConstant Γ a b c v
    (-(C/n + C * sqrt ((r:ℝ)/n)) ≤ D - μ - (μ/n)^2) ∧
      D - μ - (μ/n)^2 ≤ C/n := by
  intro C
  let N : ℝ := n.choose 2
  let K := v + (Γ:ℝ)^2 + Γ
  let M := (Γ:ℝ)*b*sqrt Γ
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hK : 0 ≤ K := by unfold K; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hcst : C = 4*(c+M+K)+3*a := by
    unfold C meanConstant M K
    ring
  have h₂ : (n:ℝ) ≤ 4*(N/n) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),← sq]
    exact pair_count hn
  have e₁ : |N * (f-g) - w + H| ≤ c * (4*(N/n)) :=
    hi.trans (mul_le_mul_of_nonneg_left h₂ hc.le)
  have e₂ : |(W + μ^2 - μ)/2 - N*(μ/n)^2| ≤ K * (4*(N/n)) :=
    (second_order hn hμ hΓ hW hV).trans (mul_le_mul_of_nonneg_left h₂ hK)
  have e₃ : |N*(D-f)| ≤ N*(a/n) := by
    rw [abs_mul,abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left hf hN.le
  have e₄ : |N*(μ-g)| ≤ N*(a/n) := by
    rw [abs_mul,abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left hg hN.le
  have he : |N*(D - μ - (μ/n)^2) + H| ≤ N*(C/n) := by
    have hk : (4*(c+K)+3*a) ≤ C := by linarith only [hcst,hM]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hk (Nat.cast_nonneg n)) hN.le)
    change |(W + μ^2 - μ)/2 - w| ≤ N * (a/n) at hw
    simp only [div_eq_mul_inv] at e₁ e₂ hw e₃ e₄ ⊢
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp e₁,abs_le.mp e₂,abs_le.mp hw,
      abs_le.mp e₃,abs_le.mp e₄]
  have h₁ : H ≤ 4*M*N*sqrt ((r:ℝ)/n) := hH.trans (loss_scale hn hb r Γ)
  have h₃ : H ≤ C*N*sqrt ((r:ℝ)/n) := by
    have hm : 4*M ≤ C := by linarith only [hcst,hK,hc,ha]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm hN.le) (Real.sqrt_nonneg _))
  constructor <;> apply le_of_mul_le_mul_left _ hN <;>
    linarith only [abs_le.mp he,h₃,h₀]

end SparseColours.RepeatMean
