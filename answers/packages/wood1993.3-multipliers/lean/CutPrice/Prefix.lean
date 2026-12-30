module

public import CutPrice.Paths

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutPrice


variable {E : Type} [DecidableEq E]

lemma decompose (c : E → ℕ) (R : ℕ) (x : ℚ) {A C : Finset E} (h : A ⊆ C)
    (low : ∀ i ∈ A, x * c i ≤ 1) (high : ∀ i ∈ C \ A, 1 ≤ x * c i) :
    score c R x C = ((C \ A).card : ℚ) + x * ((spend c A : ℚ) - R) := by
  have p : ∑ i ∈ A, cap c x i = x * spend c A := by
    rw [spend, Nat.cast_sum,mul_sum]
    exact sum_congr rfl (fun i hi => min_eq_right (low i hi))
  have q : ∑ i ∈ C \ A, cap c x i = ((C \ A).card : ℚ) := by
    calc
      _ = ∑ _i ∈ C \ A, (1:ℚ) := sum_congr rfl fun i hi => min_eq_left (high i hi)
      _ = _ := by simp
  rw [score, ← sum_sdiff h, p, q]
  ring

/-- Any tentative deletion gives an upper bound on the clipped score. See `lem:estimate`. -/
theorem estimate {E : Type} [DecidableEq E] (c : E → ℕ) (R : ℕ)
    (x : ℚ) {A C : Finset E} (h : A ⊆ C) :
    score c R x C ≤ ((C \ A).card : ℚ) + x * ((spend c A : ℚ) - R) := by
  have p : ∑ i ∈ A, cap c x i ≤ x * spend c A := by
    rw [spend, Nat.cast_sum,mul_sum]
    exact sum_le_sum fun _ _ => min_le_right _ _
  have q : ∑ i ∈ C \ A, cap c x i ≤ ((C \ A).card : ℚ) := by
    calc
      _ ≤ ∑ _i ∈ C \ A, (1:ℚ) := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp
  rw [score, ← sum_sdiff h]
  linarith

/-- An affordable family has zero rounded score at all nonnegative prices. See `lem:affordable`. -/
theorem affordable {E : Type} [DecidableEq E] {c : E → ℕ} {R : ℕ} {C : Finset E}
    (low : spend c C ≤ R) (x : ℚ) (hx : 0 ≤ x) : ⌈score c R x C⌉₊ = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [Nat.ceil_le, Nat.cast_zero]
  have h := estimate c R x (Subset.refl C)
  rw [card_sdiff_of_subset (Subset.refl C),Nat.sub_self,Nat.cast_zero,zero_add] at h
  exact h.trans (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (by exact_mod_cast low)))

/-- The reciprocal next cost maximizes the score and recovers the exact residual count. See `thm:optimum`. -/
theorem optimum {E : Type} [DecidableEq E] {c : E → ℕ} {R d : ℕ} {C L : Finset E}
    (s : Split c R C L d) :
    (∀ x : ℚ, score c R x C ≤ score c R (threshold d) C) ∧
    ⌈score c R (threshold d) C⌉₊ = (C \ L).card ∧
    Survives c R C (C \ L).card := by
  let y := threshold d
  have yp : 0 < y := by unfold y threshold; have := s.positive; positivity
  have yd : y * (d:ℚ) = 1 := by
    have dn : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s.positive)
    unfold y threshold
    field_simp
  have eq : score c R y C = ((C \ L).card : ℚ) + y * ((spend c L : ℚ) - R) := by
    refine decompose c R y s.subset (fun i hi => ?_) (fun i hi => ?_)
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.low i hi)) yp.le).trans yd.le
    · exact yd.ge.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.high i hi)) yp.le)
  have spendle : (spend c L : ℚ) ≤ R := by exact_mod_cast s.feasible
  have spendgt : (R:ℚ) < spend c L + (d:ℚ) := by exact_mod_cast s.full
  have ceil : ⌈score c R y C⌉₊ = (C \ L).card := by
    apply le_antisymm
    · rw [Nat.ceil_le,eq]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos yp.le (by linarith))
    · have lt : ((C \ L).card : ℚ) < (⌈score c R y C⌉₊ : ℚ) + 1 := by
        have h := Nat.le_ceil (score c R y C)
        nth_rw 1 [eq] at h
        linarith [mul_lt_mul_of_pos_left spendgt yp]
      have : (C \ L).card < ⌈score c R y C⌉₊ + 1 := by exact_mod_cast lt
      omega
  refine ⟨fun x => ?_,ceil,fun A sub ha => ?_⟩
  · change score c R x C ≤ score c R y C
    rw [eq]
    rcases le_total y x with larg | sm
    · exact (estimate c R x s.subset).trans (add_le_add_right
        (mul_le_mul_of_nonpos_right larg (sub_nonpos.mpr spendle)) _)
    obtain ⟨i,hi,hd⟩ := s.nextCost
    obtain ⟨ic,il⟩ := mem_sdiff.mp hi
    have sub : insert i L ⊆ C := insert_subset ic s.subset
    have qi : ((C \ insert i L).card : ℚ) + 1 = (C \ L).card := by
      have h := card_sdiff_add_card_eq_card sub
      rw [card_insert_of_notMem il] at h
      have h' := card_sdiff_add_card_eq_card s.subset
      exact_mod_cast (show (C \ insert i L).card + 1 = (C \ L).card by omega)
    have q := estimate c R x sub
    rw [show spend c (insert i L) = d + spend c L by rw [spend, sum_insert il, hd, spend],
      Nat.cast_add] at q
    linarith [mul_le_mul_of_nonneg_right sm
      (show (0:ℚ) ≤ (spend c L : ℚ) + d - R by linarith)]
  · rw [← ceil, Nat.ceil_le]
    apply (estimate c R y sub).trans
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos yp.le
      (sub_nonpos.mpr (by exact_mod_cast ha)))

/-- A common clipped bound rounds to a surviving count on every cut. See `prop:valid`. -/
theorem valid {E : Type} [DecidableEq E] {c : E → ℕ} {R : ℕ}
    {D : Finset (Finset E)} {x b : ℚ} (hx : 0 ≤ x) (h : Certifies c R D x b)
    {C : Finset E} (hc : C ∈ D) : Survives c R C ⌈b⌉₊ := by
  intro A sub ha
  rw [Nat.ceil_le]
  apply (h C hc).trans ((estimate c R x sub).trans _)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hx
    (sub_nonpos.mpr (by exact_mod_cast ha)))

end CutPrice
