module

public import ReplicaBalance.Contraction

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


open Real

lemma entropy_tangent {I : Type} [Fintype I] (w x y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : (∑ i, w i * exp (x i)) = A)
    (hy : (∑ i, w i * exp (y i)) = B) :
    ∑ i, w i * exp (x i) * (y i - x i) ≤ A * (log B - log A) := by
  have h (i : I) : w i * exp (x i) * (y i - x i) ≤
      w i * exp (x i) * (log B - log A) + (w i * exp (y i) * (A / B) - w i * exp (x i)) := by
    have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
      (y i - x i - (log B - log A))) (mul_nonneg (hw i) (exp_pos (x i)).le)
    rw [exp_sub, exp_sub, exp_sub, exp_log ha, exp_log hb] at hu
    have he : w i * exp (x i) * (exp (y i) / exp (x i) / (B / A)) =
        w i * exp (y i) * (A / B) := by field_simp
    rw [he] at hu
    linarith
  have hsum := Finset.sum_le_sum (s := univ) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    hx, hy, mul_div_cancel₀ _ hb.ne', sub_self, add_zero] at hsum
  exact hsum

variable {n m : ℕ}

lemma partition_pos (H : Spin n → ℝ) : 0 < partition H :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

lemma section_pos (H : Spin (2*m) → ℝ) (θ : Spin (2*m)) : 0 < sectionSum H θ := by
  obtain ⟨s, hs⟩ := balanced_exists m
  unfold sectionSum
  apply Finset.sum_pos'
  · intro i _
    split <;> positivity
  · exact ⟨s, mem_univ s, by simp [hs]; positivity⟩

lemma spin_sum (θ : Spin n) (f : Spin n → ℝ) :
    ∑ x, f (gauge θ x) = ∑ s, f s :=
  Equiv.sum_comp (spinEquiv θ) f

lemma tilt_sum (H : Spin (2*m) → ℝ) (θ : Spin (2*m)) :
    ∑ p : Spin (2*m) × Spin (2*m),
      central m * channel p.1 p.2 * exp (H (gauge θ p.1)) =
      central m * partition H := by
  rw [Fintype.sum_prod_type]
  calc
    _ = central m * ∑ x, exp (H (gauge θ x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← Finset.sum_mul, ← Finset.mul_sum, row_sum, mul_one]
    _ = _ := by rw [spin_sum θ (fun x => exp (H x)), partition]

lemma target_sum (H : Spin (2*m) → ℝ) (θ : Spin (2*m)) :
    ∑ p : Spin (2*m) × Spin (2*m),
      central m * channel p.1 p.2 * exp (H (gauge θ p.2)) = sectionSum H θ := by
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum]
  exact channel_transfer (fun y => exp (H (gauge θ y)))

lemma section_avg (H : Spin (2*m) → ℝ) :
    avg (sectionSum H) = central m * partition H := by
  have h : ∑ θ, sectionSum H θ = (m.centralBinom : ℝ) * partition H := by
    unfold sectionSum
    rw [Finset.sum_comm]
    calc
      _ = ∑ y : Spin (2*m), (if balanced y then (1 : ℝ) else 0) * partition H := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : balanced y
        · simp only [hy, ite_true, one_mul]
          simp_rw [gauge_comm _ y]
          exact spin_sum y (fun s => exp (H s))
        · simp [hy]
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_boole, count_balanced]
  rw [avg, h, central, div_mul_eq_mul_div]

lemma log_average (F : Spin n → ℝ) (hf : ∀ θ, 0 < F θ) :
    avg (fun θ => log (F θ)) ≤ log (avg F) := by
  have hn : (0 : ℝ) < 2^n := by positivity
  have ha : 0 < avg F := div_pos (Finset.sum_pos (fun θ _ => hf θ) univ_nonempty) hn
  have h (θ : Spin n) : log (F θ) - log (avg F) ≤ F θ / avg F - 1 := by
    rw [← log_div (hf θ).ne' ha.ne']
    exact log_le_sub_one_of_pos (div_pos (hf θ) ha)
  have hsum := Finset.sum_le_sum (s := univ) fun θ _ => h θ
  have he : ∑ θ, F θ / avg F = (2 : ℝ)^n := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, div_eq_iff ha.ne', avg, mul_div_cancel₀ _ hn.ne']
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, he, sum_const, sum_const, card_univ,
    card_spin, nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, sub_self, sub_nonpos] at hsum
  rw [avg, div_le_iff₀ hn, mul_comm]
  exact hsum

end ReplicaBalance
