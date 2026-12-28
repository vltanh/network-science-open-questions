module

public import ReplicaBalance.Gauge

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


variable {n : ℕ}

def mag (s : Spin n) : ℝ := ∑ i, (vec s i : ℝ)

lemma balanced_mag {s : Spin n} (hs : balanced s) : mag s = 0 := by
  have h := sum_spin s
  unfold balanced at hs
  have he : (∑ i, bit (s i)) = 0 := by omega
  unfold mag vec
  exact_mod_cast he

lemma orthogonal (i j : Fin n) :
    ∑ x : Spin n, (vec x i : ℝ) * (vec x j : ℝ) =
      if i = j then (2 : ℝ)^n else 0 := by
  by_cases h : i = j
  · subst j
    have hx (x : Spin n) : (vec x i : ℝ) * (vec x i : ℝ) = 1 := by
      unfold vec bit
      cases x i <;> norm_num
    simp [hx]
  · let t : Spin n := fun l => decide (i = l)
    have hi : (vec t i : ℝ) = -1 := by simp [vec, t, bit]
    have hj : (vec t j : ℝ) = 1 := by simp [vec, t, bit, h]
    have hp := spin_sum t (fun x => (vec x i : ℝ) * (vec x j : ℝ))
    simp only [gauge_vec, hi, hj, one_mul, neg_mul, Finset.sum_neg_distrib] at hp
    simp only [h, ite_false]
    linarith

lemma mag_second (n : ℕ) :
    ∑ x : Spin n, (mag x)^2 = n * (2 : ℝ)^n := by
  simp only [mag, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Spin n) (α := Fin n), orthogonal]
  simp

lemma mag_mean (n : ℕ) :
    (avg (fun x : Spin n => |mag x|))^2 ≤ n := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Spin n => (1 : ℝ))
    (fun x => |mag x|)
  simp only [one_mul, one_pow, sum_const, card_univ, card_spin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_one, sq_abs, mag_second] at h
  rw [avg, div_pow, div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

lemma comparable {x y : Spin n} (h : minus x ⊆ minus y) :
    ∑ i, (1 - (vec (gauge x y) i : ℝ)) = mag x - mag y := by
  rw [mag, mag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : x i = true → y i = true := fun hi => mem_minus.mp (h (mem_minus.mpr hi))
  rw [gauge_vec]
  unfold vec bit
  cases hx : x i <;> cases hy : y i <;> norm_num
  exact (by simp [hx, hy] at hi)

lemma nearest {x y : Spin n} (hy : y ∈ targets x) :
    ∑ i, (1 - (vec (gauge x y) i : ℝ)) = |mag x| := by
  obtain ⟨hb, ho⟩ := (Finset.mem_filter.mp hy).2
  have hh : 0 ≤ ∑ i, (1 - (vec (gauge x y) i : ℝ)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    unfold vec bit
    split <;> norm_num
  rcases ho with h|h
  · rw [comparable h, balanced_mag hb, sub_zero] at hh ⊢
    exact (abs_of_nonneg hh).symm
  · rw [gauge_comm, comparable h, balanced_mag hb, zero_sub] at hh ⊢
    exact (abs_of_nonpos (neg_nonneg.mp hh)).symm

end ReplicaBalance
