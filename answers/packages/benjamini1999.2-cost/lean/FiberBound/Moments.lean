module

public import FiberBound.Winners

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Incidence

variable {Q : Type}

def meet (J : Finset Q) (σ τ : Equiv.Perm Q) : ℝ := (chosen J σ ∩ chosen J τ).card

lemma meet_le (J : Finset Q) (σ τ : Equiv.Perm Q) : meet J σ τ ≤ J.card := by
  unfold meet
  exact_mod_cast (card_le_card inter_subset_left).trans_eq (card_chosen J σ)

lemma meet_nonneg (J : Finset Q) (σ τ : Equiv.Perm Q) : 0 ≤ meet J σ τ := by
  unfold meet; positivity

lemma ratio_eq (J : Finset Q) (σ τ : Equiv.Perm Q) :
    ratio J σ τ = meet J σ τ / (2*J.card-meet J σ τ) := by
  have h := card_union_add_card_inter (chosen J σ) (chosen J τ)
  rw [card_chosen,card_chosen,← two_mul] at h
  have h' : ((chosen J σ ∪ chosen J τ).card:ℝ) + meet J σ τ = 2*J.card := by
    unfold meet
    exact_mod_cast h
  unfold ratio
  rw [eq_sub_of_add_eq h']
  rfl

lemma meet_sum (J : Finset Q) (σ τ : Equiv.Perm Q) :
    meet J σ τ = ∑ i ∈ chosen J σ, if i ∈ chosen J τ then (1:ℝ) else 0 := by
  rw [sum_boole]
  unfold meet
  congr 2

lemma meet_falling (J : Finset Q) (σ τ : Equiv.Perm Q) :
    meet J σ τ * (meet J σ τ-1) = ∑ i ∈ chosen J σ, ∑ j ∈ (chosen J σ).erase i,
      if i ∈ chosen J τ ∧ j ∈ chosen J τ then (1:ℝ) else 0 := by
  rw [meet_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : i ∈ chosen J τ
  · rw [← add_sum_erase _ _ hi]
    simp [h]
  · simp [h]

variable [Fintype Q]

lemma first_moment (J : Finset Q) (σ : Equiv.Perm Q) :
    ∑ τ, meet J σ τ = J.card * width J := by
  simp_rw [meet_sum]
  rw [sum_comm]
  simp only [← count_sum,count_all,sum_const,nsmul_eq_mul,card_chosen]

lemma second_moment (J : Finset Q) (σ : Equiv.Perm Q) :
    ∑ τ, meet J σ τ * (meet J σ τ-1) = J.card * ((J.card-1:ℝ)*pairWidth J) := by
  simp_rw [meet_falling]
  rw [sum_comm]
  have he (i : Q) (hi : i ∈ chosen J σ) :
      (∑ τ : Equiv.Perm Q, ∑ j ∈ (chosen J σ).erase i,
        if i ∈ chosen J τ ∧ j ∈ chosen J τ then (1:ℝ) else 0) =
      (J.card-1:ℝ)*pairWidth J := by
    rw [sum_comm]
    have hp : 1 ≤ J.card := by simpa using (card_pos.mpr ⟨i,hi⟩)
    rw [sum_congr rfl (fun j hj => (pair_sum J i j).symm.trans
      (pair_count J i j (mem_erase.mp hj).1.symm)),sum_const,nsmul_eq_mul,
      card_erase_of_mem hi,card_chosen,Nat.cast_sub hp,Nat.cast_one]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_chosen]

omit [Fintype Q] in
lemma ratio_linear (J : Finset Q) (hj : 1 < J.card) (σ τ : Equiv.Perm Q) :
    ratio J σ τ ≤ meet J σ τ / (2*J.card-1) +
      meet J σ τ * (meet J σ τ-1) / (J.card*(2*J.card-1)) := by
  have hr : 1 < (J.card:ℝ) := by exact_mod_cast hj
  have hx := meet_le J σ τ
  have hn : 0 ≤ meet J σ τ*(meet J σ τ-1) := by
    rcases (chosen J σ ∩ chosen J τ).card.eq_zero_or_pos with h|h
    · simp [meet,h]
    have h' : 1 ≤ meet J σ τ := by unfold meet; exact_mod_cast h
    exact mul_nonneg (meet_nonneg _ _ _) (sub_nonneg.mpr h')
  rw [ratio_eq]
  calc
    _ = meet J σ τ / (2*J.card-1) + meet J σ τ * (meet J σ τ-1) /
        ((2*J.card-meet J σ τ)*(2*J.card-1)) := by
      have h1 : 0 < 2*J.card-meet J σ τ := by linarith
      have h2 : 0 < (2*J.card-1:ℝ) := by linarith
      field_simp
      ring
    _ ≤ _ := by
      gcongr <;> nlinarith

lemma mean_ratio (J : Finset Q) (hj : 1 < J.card) (σ : Equiv.Perm Q) :
    ∑ τ, ratio J σ τ ≤ J.card * width J * (1 / (2*J.card-1:ℝ) +
      (J.card-1:ℝ)^2 / (J.card * (2*J.card-1:ℝ) * (Fintype.card Q-1:ℝ))) := by
  refine (sum_le_sum fun τ _ => ratio_linear J hj σ τ).trans_eq ?_
  rw [sum_add_distrib,← sum_div,← sum_div,first_moment,second_moment,pairWidth]
  have hr : 1 < (J.card:ℝ) := by exact_mod_cast hj
  have hq : 1 < (Fintype.card Q:ℝ) := by exact_mod_cast hj.trans_le (card_le_univ _)
  have hq' : 0 < (Fintype.card Q-1:ℝ) := by linarith
  have h1 : 0 < (J.card:ℝ) := by linarith
  have h2 : 0 < (2*J.card-1:ℝ) := by linarith
  field_simp

def center (J : Finset Q) : ℝ := (J.card:ℝ)^2 / Fintype.card Q

lemma center_le (J : Finset Q) (hj : 1 < J.card) : center J ≤ J.card := by
  have hq : (J.card:ℝ) ≤ Fintype.card Q := by exact_mod_cast card_le_univ J
  have hp : 1 < (J.card:ℝ) := by exact_mod_cast hj
  rw [center,div_le_iff₀ (by linarith)]
  nlinarith

lemma mean_meet (J : Finset Q) (σ : Equiv.Perm Q) :
    ∑ τ, meet J σ τ = Fintype.card (Equiv.Perm Q) * center J := by
  rw [first_moment,width,center]
  ring

lemma var_meet (J : Finset Q) (hj : 1 < J.card) (σ : Equiv.Perm Q) :
    ∑ τ, (meet J σ τ - center J)^2 ≤ Fintype.card (Equiv.Perm Q) * (J.card:ℝ) := by
  have hr : 1 < (J.card:ℝ) := by exact_mod_cast hj
  have hq : (J.card:ℝ) ≤ Fintype.card Q := by exact_mod_cast card_le_univ J
  have hq' : 0 < (Fintype.card Q:ℝ) := by linarith
  have hm : 0 ≤ center J := by unfold center; positivity
  have hx : (J.card-1:ℝ)/(Fintype.card Q-1:ℝ) ≤ (J.card:ℝ)/Fintype.card Q := by
    rw [div_le_div_iff₀ (by linarith) hq']
    linarith
  have hv : (J.card-1:ℝ) * pairWidth J ≤ width J * center J := by
    rw [pairWidth,center]
    calc
      _ = width J * ((J.card-1:ℝ)*((J.card-1:ℝ)/(Fintype.card Q-1:ℝ))) := by ring
      _ ≤ width J * ((J.card:ℝ)*((J.card:ℝ)/Fintype.card Q)) := by
        have hw := width_pos (show 0 < J.card by omega)
        have hh : 0 ≤ (J.card-1:ℝ)/(Fintype.card Q-1:ℝ) :=
          div_nonneg (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hx hh (by positivity)) hw.le
      _ = _ := by ring
  have he (τ : Equiv.Perm Q) :
      (meet J σ τ-center J)^2 =
      meet J σ τ * (meet J σ τ-1) + meet J σ τ -
      (2 * center J) * meet J σ τ + (center J)^2 := by ring
  have hz : J.card * width J = Fintype.card (Equiv.Perm Q) * center J :=
    (first_moment J σ).symm.trans (mean_meet J σ)
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
    mean_meet,second_moment,sum_const,nsmul_eq_mul,card_univ]
  have ht := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg J.card)
  rw [← mul_assoc _ (width J),hz] at ht
  nlinarith [mul_le_mul_of_nonneg_left (center_le J hj) (Nat.cast_nonneg (Fintype.card (Equiv.Perm Q)))]

end Incidence

end FiberBound
