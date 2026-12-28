module

public import ReplicaBalance.Magnetization

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


variable {n m : ℕ}

def mean (f : Spin n → Spin n → ℝ) : ℝ :=
  avg fun x => ∑ y, channel x y * f x y

lemma mean_add (f g : Spin n → Spin n → ℝ) :
    mean (fun x y => f x y + g x y) = mean f + mean g := by
  simp only [mean, avg, mul_add, Finset.sum_add_distrib, add_div]

lemma mean_sum (F : Fin n → Spin n → Spin n → ℝ) :
    (∑ i, mean (F i)) = mean (fun x y => ∑ i, F i x y) := by
  simp only [mean, avg, div_eq_mul_inv, Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_comm (γ := Spin n) (α := Fin n)]

lemma mean_mono {f g : Spin n → Spin n → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    mean f ≤ mean g := by
  unfold mean avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (channel_nonneg x y)

lemma mean_const (c : ℝ) : mean (fun _ _ : Spin (2*m) => c) = c := by
  simp only [mean, avg, ← Finset.sum_mul, row_sum, one_mul, sum_const, card_univ,
    card_spin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

def loss (i : Fin n) : ℝ :=
  mean fun x y => 1 - (vec (gauge x y) i : ℝ)

lemma loss_equal (i j : Fin n) : loss i = loss j := by
  let e := Equiv.swap i j
  unfold loss mean avg
  congr 1
  refine Fintype.sum_equiv (reindex e) _ _ fun x => ?_
  refine Fintype.sum_equiv (reindex e) _ _ fun y => ?_
  rw [reindex_channel]
  change _ = channel x y * (1 - (vec (gauge x y) (e j) : ℝ))
  rw [Equiv.swap_apply_right]

lemma loss_total (i : Fin (2*m)) :
    (2*m : ℝ) * loss i = avg (fun x : Spin (2*m) => |mag x|) := by
  calc
    _ = ∑ j : Fin (2*m), loss j := by
      simp_rw [loss_equal _ i]
      simp
    _ = _ := by
      unfold loss
      rw [mean_sum (fun j x y => 1 - (vec (gauge x y) j : ℝ)), mean]
      congr 1
      funext x
      calc
        _ = ∑ y, channel x y * |mag x| := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y ∈ targets x
          · rw [nearest hy]
          · simp [channel, hy]
        _ = _ := by rw [← Finset.sum_mul, row_sum, one_mul]

lemma loss_bound (i : Fin (2*m)) : (2*m : ℝ) * (loss i)^2 ≤ 1 := by
  have h := mag_mean (2*m)
  rw [← loss_total i, mul_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  have hm : (0 : ℝ) < 2*m := by
    have hh : 0 < m := by have := i.isLt; omega
    positivity
  apply le_of_mul_le_mul_left _ hm
  rw [mul_one, ← mul_assoc, ← sq]
  exact h

lemma corr_loss (i j : Fin (2*m)) :
    0 ≤ 1 - corr i j ∧ 1 - corr i j ≤ 2 * loss i := by
  have h : 1 - corr i j = mean (fun x y => 1 -
      (vec (gauge x y) i : ℝ) * (vec (gauge x y) j : ℝ)) := by
    apply sub_eq_iff_eq_add.mpr
    unfold corr
    change 1 = _ + mean (fun x y =>
      (vec (gauge x y) i : ℝ) * (vec (gauge x y) j : ℝ))
    rw [← mean_add]
    simp only [sub_add_cancel, mean_const]
  rw [h]
  constructor
  · rw [← mean_const (m := m) 0]
    refine mean_mono fun x y => ?_
    unfold vec bit
    split <;> split <;> norm_num
  · have he : 2 * loss i = loss i + loss j := by rw [two_mul (loss i), loss_equal i j]
    rw [he, loss, loss, ← mean_add]
    refine mean_mono fun x y => ?_
    unfold vec bit
    split <;> split <;> norm_num

lemma corr_rate (i j : Fin (2*m)) : (2*m : ℝ) * (1 - corr i j)^2 ≤ 4 := by
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (corr_loss i j).1 (corr_loss i j).2 2)
    (by positivity : (0 : ℝ) ≤ 2*m)
  linarith [loss_bound i]

end ReplicaBalance
