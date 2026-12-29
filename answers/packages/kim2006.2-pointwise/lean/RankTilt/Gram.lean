module

public import RankTilt.Decoupling
public import RankTilt.Sensitivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {M B : V → V → ℝ} {A D : ℝ}

def gram (B : V → V → ℝ) (i j : V) : ℝ := ∑ k, B k i * B k j

def energy (B : V → V → ℝ) (I : Finset V) (z : V → ℝ) : ℝ :=
  ∑ i, matrixRow B I z i ^ 2

theorem energy_nonneg (B : V → V → ℝ) (I : Finset V) (z : V → ℝ) :
    0 ≤ energy B I z := sum_nonneg fun _ _ => sq_nonneg _

theorem gram_row (B : V → V → ℝ) (I : Finset V) (z : V → ℝ) (i : V) :
    matrixRow (gram B) I z i = ∑ k, B k i * matrixRow B I z k := by
  simp only [matrixRow,gram,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem gram_energy (B : V → V → ℝ) (I : Finset V) (z : V → ℝ) :
    (∑ i ∈ I, z i * matrixRow (gram B) I z i) = energy B I z := by
  simp only [gram_row,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [←mul_assoc,←sum_mul]
  rw [show (∑ i ∈ I, z i * B k i) = matrixRow B I z k by simp [matrixRow,mul_comm]]
  exact (sq _).symm

theorem gram_diag (hm : boundedMatrix M A D) (hb : ∀ i j, |B i j| ≤ M i j) (j : V) :
    0 ≤ gram B j j ∧ gram B j j ≤ A*D := by
  unfold gram
  refine ⟨sum_nonneg fun _ _ => mul_self_nonneg _,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm.2.2.2.2 j) hm.1)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←sq,←sq_abs,sq]
  exact mul_le_mul ((hb i j).trans (hm.2.2.1 i j).2) (hb i j) (abs_nonneg _) hm.1

theorem transpose_bound (hm : boundedMatrix M A D) (hb : ∀ i j, |B i j| ≤ M i j)
    (z : V → ℝ) :
    (∑ i, (∑ k, B k i * z k)^2) ≤ D^2*∑ k, z k^2 := by
  obtain ⟨_,hD,hM,hr,hc⟩ := hm
  calc
    _ ≤ ∑ i, D * ∑ k, M k i * z k^2 := by
      refine sum_le_sum fun i _ => ?_
      have h₀ (k : V) := (hM k i).1
      have h := weighted_cauchy univ (fun k => M k i) (fun k => |z k|) h₀
      simp only [sq_abs] at h
      apply le_trans _ (h.trans (mul_le_mul_of_nonneg_right (hc i)
        (sum_nonneg fun k _ => mul_nonneg (h₀ k) (sq_nonneg _))))
      rw [←sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb k i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,sum_comm,sq,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hD
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (hr k) (sq_nonneg _)

theorem gram_bound (hm : boundedMatrix M A D) (hb : ∀ i j, |B i j| ≤ M i j)
    (I : Finset V) (z : V → ℝ) :
    energy (gram B) I z ≤ D^2 * energy B I z := by
  simp only [energy,gram_row]
  exact transpose_bound hm hb _

variable [DecidableEq V] {p K : ℝ} {I S : Finset V}

omit [Fintype V] in
theorem row_of_tame (hb : ∀ i j, |B i j| ≤ M i j) (h : tame M p K I S) (i : V) :
    |matrixRow B I (bit p S) i| ≤ K := by
  apply le_trans _ (h i)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb i j) (abs_nonneg _)

theorem gram_of_tame (hm : boundedMatrix M A D) (hb : ∀ i j, |B i j| ≤ M i j)
    (hk : 0 ≤ K) (h : tame M p K I S) (i : V) :
    |matrixRow (gram B) I (bit p S) i| ≤ D*K := by
  rw [gram_row]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hm.2.2.2.2 i) hk)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hb k i) (row_of_tame hb h k) (abs_nonneg _) (hm.2.2.1 k i).1

theorem energy_split (B : V → V → ℝ) (p : ℝ) (I S : Finset V) :
    energy B I (bit p S) =
      (∑ i ∈ I, gram B i i * (bit p S i)^2) + quadForm (gram B) p I S := by
  rw [←gram_energy,quadForm,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [matrixRow,mul_sum]
  have h₁ : gram B i i * (bit p S i)^2 =
      ∑ j ∈ I, if i = j then gram B i j * (bit p S i)^2 else 0 := by simp [hi]
  rw [h₁,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split
  · subst j
    ring
  ring

theorem energy_subset (B : V → V → ℝ) (p b : ℝ) (I J S : Finset V) :
    (∑ i ∈ I, (4*b*matrixRow B J (bit p S) i)^2) ≤ 16*b^2 * energy B J (bit p S) := by
  have h₀ := sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (f:=fun i => (matrixRow B J (bit p S) i)^2) (fun _ _ _ => sq_nonneg _)
  simp only [mul_pow,←mul_sum]
  rw [show (4:ℝ)^2 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left h₀ (by positivity)

end RankTilt
