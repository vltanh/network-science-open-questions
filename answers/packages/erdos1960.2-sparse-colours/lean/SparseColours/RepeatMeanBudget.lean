module

public import SparseColours.RepeatMeanBalance
public import SparseColours.RepeatMeanMoment
public import SparseColours.RepeatFinite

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

private lemma late_diagonal (hn : 2 ≤ n) (hs : L ≤ n.choose 2) (hl : L ≤ Γ*n)
    (k d : ℕ) (hd : k+d = L) :
    |mixedSurvival q n r k d| ≤ penalty Γ * drawSurvival q n r L := by
  rw [Repeated.mixed_eq,abs_of_nonneg
    (avg_nonneg fun _ => draws_nonneg (feasible_nonneg _ _) _ _),← hd]
  exact Repeated.condition_prefix hn (by omega) (by omega) (feasible_nonneg q r) d

private lemma total_masses (L : ℕ) :
    ∑ m ∈ range L, Repeated.masses q n r (m+1) ≤ 3 := by
  have h := add_le_add (Repeated.sum_next q r n 0 L) (Repeated.sum_next q (r-1) n 1 L)
  norm_num at h
  simp only [Repeated.masses,Nat.add_sub_cancel,show ∀ m : ℕ, m+1-2=m-1 by omega,
    sum_add_distrib]
  exact h

/-- The first moment of survival gives the leading term. The expected losses
from repeated pairs are subtracted, and the remaining error is summable
along diagonals before weighting by the prefix lengths. -/
lemma survival_balance (Γ : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r : ℕ,
      let g := simpleSuccess q n r
      let L := Γ*n
      ∃ H : ℝ, 0 ≤ H ∧ H ≤ L * (B * sqrt L * sqrt r) ∧
        |(n.choose 2:ℝ) * ((∑ m ∈ range (L+1), drawSurvival q n r m) -
           ∑ m ∈ range (L+1), g m) - (∑ m ∈ range (L+1), (m:ℝ)*g m) + H| ≤
          L*C + (L:ℝ)^2 * (penalty Γ * drawSurvival q n r L) := by
  obtain ⟨B,hB,h⟩ := repeat_sum Γ
  let D := 8 * (Γ:ℝ)^2 * penalty Γ
  have hp : 0 < penalty Γ := Real.exp_pos _
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨B,D*3+1,hB,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*(2*Γ)+2)] with n hn
  intro q _ hq r g L
  have hn' : 2 ≤ n := by omega
  have hs : 2*(Γ*n) < n.choose 2 := by
    rw [← mul_assoc]
    exact many_edges hn
  have hL : L < n.choose 2 := by unfold L; omega
  have hi (i : ℕ) (_ : i ≤ L) := Repeated.mixed_base q r n i
  have hj (i : ℕ) (hi : i ≤ L) : mixedSurvival q n r i 0 = g i :=
    Repeated.mixed_simple q r (hi.trans hL.le)
  let ε := fun m => D * Repeated.masses q n r m
  have hε (m : ℕ) : 0 ≤ ε m := mul_nonneg hD (Repeated.masses_nn q r hn' m)
  have hc : ∑ m ∈ range L, ε (m+1) ≤ D*3+1 := by
    unfold ε
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (total_masses L) hD).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨H,h₀,h₁,h₂⟩ := balance (N:=(n.choose 2:ℝ)) (e:=repeatBound q Γ n r) L
    hε (fun _ => repeat_nonneg _) hi hj (fun _ _ => Repeated.mass_error q r hn' hs)
    (late_diagonal hn' hL.le (Γ:=Γ) le_rfl)
    (fun k d hkd => Repeated.repeat_step Γ n hn' q r k d (by omega) (by omega))
  refine ⟨H,h₀,h₁.trans (mul_le_mul_of_nonneg_left (h hq hn' le_rfl)
    (Nat.cast_nonneg _)),?_⟩
  exact h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) le_rfl)

end SparseColours.RepeatMean
