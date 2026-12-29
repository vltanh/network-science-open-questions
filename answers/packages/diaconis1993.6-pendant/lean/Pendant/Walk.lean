module

public import Pendant.Transfer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

/-- The clique form equals the centered sum of squares times the clique size. See `lem:clique`. -/
theorem cliqueIdentity {V : Type} [Fintype V] (g : V → ℝ) (c : ℝ)
    (hc : ∑ i, (g i - c) = 0) :
    (∑ i, ∑ j, (g i - g j)^2) / 2 = (Fintype.card V : ℝ) * ∑ i, (g i - c)^2 := by
  have hrow (i : V) : ∑ j, (g i-g j)^2 =
      (Fintype.card V : ℝ)*(g i-c)^2 + ∑ j, (g j-c)^2 := by
    calc
      _ = ∑ j, ((g i-c)^2 + (g j-c)^2 - 2*(g i-c)*(g j-c)) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hc,sum_const,card_univ,nsmul_eq_mul]
        ring
  simp_rw [hrow]
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

omit [Fintype V] in
private lemma attached (g : V → ℝ) (H : Finset V) (a c t : ℝ) :
    t*((H.card:ℝ)*(a-c)^2 + ∑ i ∈ H, (g i-c)^2) ≤
    (t+1)*(∑ i ∈ H, (a-g i)^2) + (t^2+2*t)*(∑ i ∈ H, (g i-c)^2) := by
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [sq_nonneg ((a-g i)-t*(g i-c))]

/-- A lower bound on the walk gap tends to one uniformly over attachment sets. See `thm:walk`. -/
theorem fastWalk {V : Type} [Fintype V] (H : Finset V) (t : ℝ)
    (ht : 1 ≤ t) (hm : t^2 ≤ (Fintype.card V : ℝ)) :
    Controls (walkMass H) (walkEnergy H) (t/(t+2)) := by
  intro f
  let m := (Fintype.card V : ℝ)
  let c := (∑ i, f.2 i) / m
  have mp : 0 < m := by unfold m; nlinarith
  have hc : ∑ i, (f.2 i - c) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    change (∑ i, f.2 i) - m*((∑ i, f.2 i)/m) = 0
    rw [mul_div_cancel₀ _ mp.ne',sub_self]
  refine ⟨c,?_⟩
  unfold walkMass walkEnergy
  rw [cliqueIdentity _ c hc,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith : 0 < t+2)).2
  have h₁ := attached f.2 H f.1 c t
  have h₂ : (∑ i ∈ H, (f.2 i-c)^2) ≤ ∑ i, (f.2 i-c)^2 :=
    sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
  have h₃ : 0 ≤ ∑ i ∈ H, (f.1-f.2 i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₄ : 0 ≤ ∑ i, (f.2 i-c)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₅ := mul_le_mul_of_nonneg_left h₂ (by nlinarith : 0 ≤ t^2+2*t)
  have h₆ := mul_le_mul_of_nonneg_right
    (by nlinarith : t^2+t ≤ 2*(Fintype.card V:ℝ)) h₄
  linarith only [h₁,h₃,h₅,h₆]

end Pendant
