module

public import ReceiverTest.ProfileSum
public import ReceiverTest.Balance

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

variable {n : ℕ}

lemma locked_fit (A : Digraph n) (hn : 0 < n) {Δ T : ℝ}
    (hΔ : validMargin A Δ) (ht : 12*(1+Δ)^2 ≤ T)
    (u v a b : Fin n → ℝ) (ρ : ℝ)
    (su : ∑ i, u i = T) (sv : ∑ j, v j = T)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ Δ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ Δ)
    (hr : ∀ i, u i + paired A i = out A i)
    (hc : ∀ j, (v j + paired A j)*b j = incoming A j * b j) :
    fitLog A a b ρ ≤ fullValue u v T + 5*(1+Δ)^2 := by
  have hd := nonnegative_delta A hn hΔ
  let h := (1+Δ)^2
  have hh : 0 < h := by unfold h; positivity
  have hp : 0 < T := by unfold h at hh; linarith
  let z := fun i j => u i*v j/T
  have h₁ := locked_cost A hΔ v (fun j => (hv j).2)
  have h₂ (j) : (∑ i, if locked A i j then u i else 0) ≤ h := by
    refine le_trans ?_ (locked_cost A hΔ u (fun i => (hu i).2) j)
    exact (sum_congr rfl fun i _ => by rw [locked_symm A i j]).le
  obtain ⟨y,hy,hY,hy₀,hf,hg⟩ := balanceForbidden (locked A) u v T h hh ht
    (fun i => (hu i).1) (fun j => (hv j).1) su sv h₁ h₂
  have hz₀ (i j) : 0 ≤ z i j :=
    div_nonneg (mul_nonneg (hu i).1 (hv j).1) hp.le
  have hz (i j) : z i j ≤ h/T := by
    apply div_le_div_of_nonneg_right _ hp.le
    exact (mul_le_mul (hu i).2 (hv j).2 (hv j).1 hd).trans (by unfold h;nlinarith)
  have hg' (i j) (hij : ¬ locked A i j) : |y i j - z i j| ≤ 4*(h/T)*z i j := by
    rw [← mul_div_assoc 4 h T]
    exact hg i j hij
  have hT : 12*(h/T) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one hp]
    exact ht
  have hz' (i j) (hij : z i j = 0) : y i j = 0 := by
    by_cases he : locked A i j
    · exact hf i j he
    simpa [hij,abs_nonpos_iff] using hg' i j he
  have hp' : (∑ i, ∑ j, if locked A i j then u i*v j/T else 0) ≤ h := by
    calc
      _ ≤ ∑ i, u i*h/T := by
        refine sum_le_sum fun i _ => ?_
        calc
          _ = u i*(∑ j, if locked A i j then v j else 0)/T := by
            simp only [mul_sum,sum_div,mul_ite,mul_zero,ite_div,zero_div]
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁ i) (hu i).1) hp.le
      _ = _ := by rw [← sum_div,← sum_mul,su,mul_div_cancel_left₀ _ hp.ne']
  have he := fit_pair A z y (div_nonneg hh.le hp.le) hT hz₀ hz hy₀ hf hg' a b ρ
  exact (fit_sum A z y u v a b ρ hy hY hr hc he).trans
    (cost_sum A y u v hp su sv hy hY hz' hp')

lemma residual_bounds (A : Digraph n) {Δ : ℝ} (hΔ : validMargin A Δ) :
    (∀ i, 0 ≤ residualOut A i ∧ residualOut A i ≤ Δ) ∧
    (∀ i, 0 ≤ residualIn A i ∧ residualIn A i ≤ Δ) := by
  refine ⟨fun i => ⟨(residual_nonneg A i).1,?_⟩,fun i => ⟨(residual_nonneg A i).2,?_⟩⟩
  · exact (sub_le_self _ (paired_bound A i).1).trans (hΔ i).1
  · exact (sub_le_self _ (paired_bound A i).1).trans (hΔ i).2

lemma large_full (A : Digraph n) (hn : 0 < n) {Δ : ℝ}
    (hΔ : validMargin A Δ) (ht : 12*(1+Δ)^2 ≤ remaining A)
    (a b : Fin n → ℝ) (ρ : ℝ) :
    fitLog A a b ρ ≤ fullValue (residualOut A) (residualIn A) (remaining A) + 5*(1+Δ)^2 := by
  obtain ⟨hu,hv⟩ := residual_bounds A hΔ
  exact locked_fit A hn hΔ ht _ _ a b ρ (sum_residualOut A) (sum_residualIn A) hu hv
    (fun _ => sub_add_cancel _ _) (fun _ => by rw [residualIn,sub_add_cancel])

lemma large_sender (A : Digraph n) (hn : 0 < n) {Δ : ℝ}
    (hΔ : validMargin A Δ) (ht : 12*(1+Δ)^2 ≤ remaining A)
    (a : Fin n → ℝ) (ρ : ℝ) :
    fitLog A a 0 ρ ≤ senderValue (residualOut A) (remaining A) + 5*(1+Δ)^2 := by
  have hd := nonnegative_delta A hn hΔ
  have hp : 0 < remaining A := lt_of_lt_of_le (by positivity) ht
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨hu,_⟩ := residual_bounds A hΔ
  have sv : (∑ _j : Fin n, remaining A/n) = remaining A := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne']
  have hv : remaining A/n ≤ Δ := by
    rw [div_le_iff₀ hn', ← sum_residualOut]
    simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => (hu i).2)
  rw [← uniform_value _ _ hn hp]
  exact locked_fit A hn hΔ ht _ _ a 0 ρ (sum_residualOut A) sv hu
    (fun _ => ⟨by positivity,hv⟩)
    (fun _ => sub_add_cancel _ _) (fun _ => by simp)

end Margins

end ReceiverTest
