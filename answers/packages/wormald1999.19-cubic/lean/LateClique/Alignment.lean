module

public import LateClique.ScoreStep

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}

def alignment (χ : Pattern L) (t : ℕ) (ω : Drawing n L) :=
  if consistent χ ω t then (1:ℝ) else 0

lemma alignment_nonneg (χ : Pattern L) (t : ℕ) (ω : Drawing n L) :
    0 ≤ alignment χ t ω := by unfold alignment; split <;> norm_num

lemma alignment_bound (hn : 0 < n) (d b : ℕ) (χ : Pattern L)
    (hi : i ≤ j) (hj : j ≤ 2*L) :
    blockMean d b j (alignment (n:=n) χ j) ≤ blockMean d b i (alignment (n:=n) χ i) := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ t hit ih =>
    obtain ⟨p,hp⟩ := pos_exists hj
    refine le_trans (blockMean_step hn hp _ _ (alignment_nonneg χ t) ?_) (ih (by omega))
    intro ω _
    have hh (x : Fin n) (_ : x ∈ available d ω t) :
        alignment χ (t+1) (Function.update ω p x) ≤ alignment χ t ω := by
      unfold alignment
      split
      · rename_i h
        rw [ite_eq_left (h.update_pre hp)]
      split <;> norm_num
    refine (sum_le_sum hh).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α:=ℝ)).mpr (card_le_card (available_mono d ω (start_le b t))))
      (alignment_nonneg χ t ω)

lemma ratio_small (hρ : 1 ≤ ρ) (hn : 2*ρ ≤ n) :
    0 < (1:ℝ)/n ∧ (1:ℝ)/n ≤ ρ/n ∧ ρ/n ≤ 1/2 := by
  have hn' : 0 < (n:ℝ) := by linarith
  exact ⟨by positivity,div_le_div_of_nonneg_right hρ hn'.le,
    (div_le_iff₀ hn').mpr (by linarith)⟩

lemma backward_score (hd : 2 ≤ d) (hρ : 1 ≤ ρ) (hn : 2*ρ ≤ n)
    (hA : plenty n L d b J ρ) (χ : Pattern L) (r : ℕ) (hL : J ≤ 2*L)
    (hi : i ≤ J) :
    ∃ z : ℝ, (1-ρ/n)^(J-i) ≤ z ∧ z ≤ 1 ∧
      ((tally χ J false:ℝ) - tally χ i false) / n * (1-ρ/n)^(J-i) ≤ 1-z ∧
      blockMean d b J (alignment (n:=n) χ J) ≤ blockMean d b i (score (n:=n) χ r i z) := by
  obtain ⟨hu,hv,hw⟩ := ratio_small hρ hn
  have hp : 0 < 1-ρ/n := by linarith
  have hn' : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
  induction hi using Nat.decreasingInduction with
  | self =>
    exact ⟨1,by simp,le_rfl,by simp,by unfold score alignment; simp⟩
  | of_succ i hi ih =>
    obtain ⟨p,hp'⟩ := pos_exists (hi.trans_le hL)
    obtain ⟨z,hz,hzu,hgap,hs⟩ := ih
    have hz' := lt_of_lt_of_le (pow_pos hp _) hz
    have h₁ : J-i = J-(i+1)+1 := by omega
    rw [tally_succ _ hp'] at hgap
    cases hc : χ p
    · refine ⟨z*(1-1/n),?_,?_,?_,hs.trans ?_⟩
      · rw [h₁,pow_succ]
        exact mul_le_mul hz (by linarith) hp.le hz'.le
      · nlinarith
      · simp only [hc,ite_true,Nat.cast_add,Nat.cast_one] at hgap
        rw [h₁,pow_succ]
        have h₂ : (1-ρ/n)^(J-(i+1)) ≤ 1 := pow_le_one₀ hp.le (by linarith)
        have h₃ : (1-ρ/n)^(J-(i+1)) * (1-ρ/n) ≤ 1 := by nlinarith
        simp only [div_eq_mul_inv,one_mul] at *
        nlinarith only [mul_le_mul_of_nonneg_right hgap hp.le,
          mul_le_mul_of_nonneg_right h₃ hu.le,
          mul_le_mul_of_nonneg_right (sub_nonneg.mpr hzu) (sub_nonneg.mpr hv)]
      exact blockMean_step hn' hp' _ _
        (score_nonneg (mul_nonneg hz'.le (by linarith)) _ _ _)
        (fun ω _ => sum_blue hd hn' hp' hc hz'.le hzu _ _ ω)
    refine ⟨z+(ρ/n)*(1-z),?_,?_,?_,hs.trans ?_⟩
    · rw [h₁,pow_succ]
      nlinarith
    · nlinarith
    · simp only [hc,Bool.true_eq_false,ite_false,add_zero] at hgap
      rw [h₁,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right hgap hp.le]
    exact blockMean_step hn' hp' _ _
      (score_nonneg (by nlinarith) _ _ _)
      (fun ω _ => sum_red hd hn' hp' (by linarith) hA hi hz' hzu _ _ ω)

end LateClique
