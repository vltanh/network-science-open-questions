module

public import DelayLayout.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DelayLayout

private theorem scale_pos (r : Journey) (k : ℕ) : 0 < radius r k :=
  mul_pos r.pos (by positivity)

private theorem twice (r : Journey) (k : ℕ) :
    radius r (k+1) = 2 * radius r k := by
  unfold radius
  rw [pow_succ]
  ring

theorem ordered {r : Journey} {k : ℕ} (ha : first r k)
    (hb : first r (k+1)) : r.t k ≤ r.t (k+1) := by
  by_contra! h
  have h' := hb.1
  rw [twice] at h'
  linarith [ha.2 _ h, scale_pos r k]

private theorem before {r : Journey} {k : ℕ} (ha : first r k) :
    ∃ i, i+1 = r.t k ∧ r.d i < radius r k := by
  have ht : r.t k ≠ 0 := by
    intro h
    have h' := ha.1
    rw [h, r.start] at h'
    exact (scale_pos r k).not_ge h'
  exact ⟨r.t k - 1, by omega, ha.2 _ (by omega)⟩

/-- A quick first passage needs a large step bound. `lem:passage` -/
theorem passage {r : Journey} {L k : ℕ} (ha : first r k)
    (hb : first r (k+1)) (ht : r.t (k+1) ≤ r.t k + L) : jump r L k := by
  obtain ⟨i, hi, hstart⟩ := before ha
  have hord := ordered ha hb
  by_contra hn
  have step (j : ℕ) (hj : j < r.t (k+1)) :
      ((L : ℝ)+1) * (r.d (j+1) - r.d j) ≤ radius r k := by
    refine le_trans (mul_le_mul_of_nonneg_left (r.step j) (by positivity)) ?_
    by_contra! h
    exact hn ⟨j, hj, by rw [← twice]; exact hb.2 j hj, h.le⟩
  have total (m : ℕ) (hm : i+m ≤ r.t (k+1)) :
      ((L : ℝ)+1) * (r.d (i+m) - r.d i) ≤ (m : ℝ) * radius r k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith [ih (by omega), step (i+m) (by omega)]
  have ht' := total (r.t (k+1) - i) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at ht'
  have hstop := hb.1
  rw [twice] at hstop
  have hn' : ((r.t (k+1) - i : ℕ) : ℝ) ≤ (L : ℝ)+1 := by exact_mod_cast (show
      r.t (k+1) - i ≤ L + 1 by omega)
  have hlt : radius r k < r.d (r.t (k+1)) - r.d i := by linarith
  exact (mul_lt_mul_of_pos_left hlt (show 0 < (L : ℝ)+1 by positivity)).not_ge
    (ht'.trans (mul_le_mul_of_nonneg_right hn' (scale_pos r k).le))

/-- Energy of a large excursion. `lem:excursion` -/
theorem excursion {J : ℕ} {M c : ℝ} (hm : 0 < M) (h : rough J M c) :
    1 ≤ 512 * M^2 * ((J : ℝ)+1) * c := by
  obtain ⟨v, he, hsum⟩ := h
  have hc := sum_mul_sq_le_sq_mul_sq (range (J+1)) (fun _ => (1 : ℝ))
    (fun j => v (j+1) - v j)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one, sum_range_sub] at hc
  have hsq : (v (J+1)-v 0)^2 ≤ ((J : ℝ)+1) * (2*c) :=
    hc.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  calc
    1 ≤ (16 * M * |v (J+1)-v 0|)^2 := by
      rw [sq]
      simpa using mul_le_mul he he zero_le_one
        (mul_nonneg (mul_nonneg (by norm_num) hm.le) (abs_nonneg _))
    _ = (16*M)^2 * (v (J+1)-v 0)^2 := by rw [mul_pow, sq_abs]
    _ ≤ (16*M)^2 * (((J : ℝ)+1) * (2*c)) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by ring

end DelayLayout
