module

public import SparseColours.RepeatMeanBalance
public import SparseColours.RepeatMeanMoment
public import SparseColours.RelativeMass
public import SparseColours.RepeatEdges

/-! Occupation of the exact budget controls crossings on previously used pairs. -/

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.RepeatMean

open Occ
open Real (sqrt)

variable {L Γ n q r : ℕ} [NeZero q]

private def repeatBound (q : ℕ) [NeZero q] (Γ n r m : ℕ) :=
  penalty Γ * r * (drawSurvival q n r m - drawSurvival q n (r-1) m)

private lemma repeat_nonneg (m : ℕ) : 0 ≤ repeatBound q Γ n r m := by
  have hh (x : Graph (Fin n)) : feasible q (r-1) x ≤ feasible q r x := by
    unfold feasible
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    (sub_nonneg.mpr (draws_le hh m 0))

private lemma root_step (r : ℕ) :
    r * (sqrt r - sqrt (↑(r-1:ℕ))) ≤ sqrt r := by
  have h₁ : (r:ℝ) ≤ (↑(r-1:ℕ):ℝ) + 1 := by
    exact_mod_cast (show r ≤ r-1+1 by omega)
  have h₂ : (↑(r-1:ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
  have ha : sqrt r * (sqrt r - sqrt (↑(r-1:ℕ))) ≤ 1 := by
    linarith only [h₁,Real.sq_sqrt (Nat.cast_nonneg r),Real.sq_sqrt (Nat.cast_nonneg (r-1)),
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg ↑(r-1:ℕ))]
  have hb := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg r)
  rwa [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg r),mul_one] at hb

private lemma repeat_sum (Γ : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {q : ℕ} [NeZero q], 3 ≤ q → ∀ {n r L : ℕ}, 2 ≤ n → L ≤ Γ*n →
      (∑ i ∈ range L, repeatBound q Γ n r i) ≤ B * sqrt L * sqrt r := by
  obtain ⟨K,hK,h⟩ := budget_stability Γ
  have hp : 0 < penalty Γ := Real.exp_pos _
  refine ⟨penalty Γ*K,by positivity,?_⟩
  intro q _ hq n r L hn hl
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa
  have := pair_nonempty hn'
  have hs := h hn' q hq (r-1) r L (Nat.sub_le _ _) (by simpa)
  rw [avg_sub,mean_total,mean_total] at hs
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ L))
    (fun _ _ _ => repeat_nonneg _)) ?_
  unfold repeatBound drawSurvival
  rw [← mul_sum,sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ penalty Γ*r)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (root_step r)
    (show 0 ≤ penalty Γ*K*sqrt L by positivity)]

/-- Comparison with the first moment of the survival function on a linear interval. -/
lemma survival_balance (step : RepeatStep) (law : SamplingLaw) (Γ : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r : ℕ,
      let g := simpleSuccess q n r
      let L := Γ*n
      |(n.choose 2:ℝ) * ((∑ m ∈ range (L+1), drawSurvival q n r m) -
         ∑ m ∈ range (L+1), g m) - ∑ m ∈ range (L+1), (m:ℝ)*g m| ≤
        (L:ℝ)^2 * (2*(C/sqrt n) + g L) + L * (B * sqrt L * sqrt r) := by
  obtain ⟨B,hB,h⟩ := repeat_sum Γ
  obtain ⟨C,hC,hc⟩ := law.mixed Γ
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [hc,eventually_ge_atTop (2*Γ+2)] with n hm hn
  intro q _ hq r g L
  have hn' : 2 ≤ n := by omega
  have hs : L < n.choose 2 := many_edges hn
  have hi (i : ℕ) (_ : i ≤ L) := Repeated.mixed_base q r n i
  have hj (i : ℕ) (hi : i ≤ L) : mixedSurvival q n r i 0 = g i :=
    Repeated.mixed_simple q r (hi.trans hs.le)
  have hd (k d : ℕ) (hkd : k+d < L) := step Γ n hn' q r k d (by omega) (by omega)
  have hb := balance (N:=(n.choose 2:ℝ)) (e:=repeatBound q Γ n r) L
    (div_nonneg hC.le (Real.sqrt_nonneg _)) (fun _ => repeat_nonneg _)
    hi hj (hm q hq r) (fun k d hkd => by
      rw [abs_of_nonneg (hd k d hkd).1]
      exact (hd k d hkd).2)
  rw [abs_of_nonneg (show 0 ≤ g L from success_nn _ _ _ _)] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h hq hn' le_rfl)
    (Nat.cast_nonneg _)))

end SparseColours.RepeatMean
