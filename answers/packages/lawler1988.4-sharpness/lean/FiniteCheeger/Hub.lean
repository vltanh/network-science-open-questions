module

public import FiniteCheeger.Sharp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

variable {V I : Type} [Fintype V] [Fintype I]

private theorem diffSq (x y : V → ℝ) :
    ∑ i, (x i - y i)^2 =
      (∑ i, (x i)^2) - 2*(∑ i, x i * y i) + ∑ i, (y i)^2 := by
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Orthogonality bound for the line projections in the central graph, `lem:projection`. -/
theorem projection {V I : Type} [Fintype V] [Fintype I] (g : V → ℝ) (p : I → V → ℝ)
    (ho : ∀ i j, i ≠ j → ∑ x, p i x * p j x = 0)
    (hp : ∀ i, ∑ x, g x * p i x = ∑ x, (p i x)^2) :
    ((Fintype.card I : ℝ) - 1) * (∑ x, (g x)^2) ≤
      ∑ i, ∑ x, (g x - p i x)^2 := by
  let q : V → ℝ := fun x => ∑ i, p i x
  have h1 : ∑ x, g x * q x = ∑ i, ∑ x, (p i x)^2 := by
    simp only [q,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => hp i
  have h2 : ∑ x, (q x)^2 = ∑ i, ∑ x, (p i x)^2 := by
    simp only [q,sq,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm,sum_eq_single i]
    · intro j _ h
      exact ho i j h.symm
    · simp
  have h3 := sum_nonneg (s:=univ) (fun x _ => sq_nonneg (g x - q x))
  rw [diffSq,h1,h2] at h3
  simp only [fun i => diffSq g (p i),hp,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  linarith

/-- Combining the oriented cut estimate with central expansion, `lem:assemble`. -/
theorem assemble {T H Q F W C δ ε L : ℝ} (hH : 0 ≤ H) (hL : 0 < L)
    (hw : W ≤ 2 * ε * L^2) (hT : 0 ≤ T) (hs : 2*(T+H) ≤ W + L^2)
    (hf : δ*T - C*H ≤ F) (hq : 0 ≤ Q)
    (hd : δ + C ≤ Q * (1/2-ε)) :
    δ * (T + H) ≤ F + Q * H * (1 - H/L^2) := by
  have hv : H / L^2 ≤ 1/2 + ε := (div_le_iff₀ (by positivity)).mpr (by
    linarith only [hw,hT,hs])
  have hk : δ + C ≤ Q * (1-H/L^2) := hd.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hv]) hq)
  linarith only [hf, mul_le_mul_of_nonneg_right hk hH]

end FiniteCheeger
