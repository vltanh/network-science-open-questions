module

public import OrderedFlags.Geometry

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

def hit (w : V → ℕ) (a : Dual F V) : ℕ :=
  ∑ y, if a y = 1 then w y else 0

def poor (q : ℕ) (w : V → ℕ) : Finset (Dual F V) :=
  univ.filter fun a => 2 * q * hit w a ≤ ∑ y, w y

lemma first_moment (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hd : 2 ≤ D) (w : V → ℕ) :
    q * (∑ a : Dual F V, hit w a) + q ^ D * w 0 = q ^ D * ∑ y, w y := by
  unfold hit
  rw [sum_comm,mul_sum,mul_sum]
  rw [show q ^ D * w 0 = ∑ y : V, if y = 0 then q ^ D * w y else 0 by simp,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y = 0
  · simp [hy]
  rw [ite_eq_right hy,add_zero,← sum_filter,sum_const,smul_eq_mul,degree_eq hq hD hy,
      ← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ D)]

private lemma pair_moment (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hd : 2 ≤ D) (w : V → ℕ) {B : ℕ} (hw : ∀ y, w y ≤ B) (y z : V) :
    q ^ 2 * (∑ a : Dual F V, (if a y = 1 then w y else 0) *
      (if a z = 1 then w z else 0)) ≤
      q ^ D * w y * w z + if z = y then q * q ^ D * B * w y else 0 := by
  have he (a : Dual F V) : (if a y = 1 then w y else 0) * (if a z = 1 then w z else 0) =
      if a y = 1 ∧ a z = 1 then w y * w z else 0 := by split_ifs <;> simp_all
  simp_rw [he]
  rw [← sum_filter,sum_const,smul_eq_mul,← mul_assoc]
  by_cases hz : z = y
  · subst z
    rw [ite_eq_left rfl]
    apply le_add_left
    simp only [and_self]
    by_cases hy : y = 0
    · simp [hy]
    rw [degree_eq hq hD hy,show q ^ 2 * q ^ (D - 1) = q * q ^ D by
      rw [← pow_add,← pow_succ']; congr 1; omega]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hw _))
  rw [ite_eq_right hz,add_zero,mul_assoc (q ^ D)]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_left _ (codegree_le hq hD (Ne.symm hz))).trans ?_
  rw [← pow_add,Nat.add_sub_of_le hd]

lemma second_moment (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hd : 2 ≤ D) (w : V → ℕ) {B : ℕ} (hw : ∀ y, w y ≤ B) :
    q ^ 2 * (∑ a : Dual F V, hit w a ^ 2) ≤
      q ^ D * (∑ y, w y)^2 + q * q ^ D * B * ∑ y, w y := by
  have h := sum_le_sum (s := univ) (fun y _ => sum_le_sum (s := univ)
    (fun z _ => pair_moment hq hD hd w hw y z))
  simp only [sum_add_distrib,← mul_sum, sum_ite_eq', mem_univ,ite_true] at h
  have hc (x : V) :
      (∑ z, ∑ a : Dual F V, (if a x = 1 then w x else 0) * (if a z = 1 then w z else 0)) =
      ∑ a : Dual F V, ∑ z, (if a x = 1 then w x else 0) * (if a z = 1 then w z else 0) :=
    sum_comm
  simp_rw [hc] at h
  rw [sum_comm] at h
  simpa only [← mul_sum, ← sum_mul, hit, pow_two, mul_assoc] using h

private lemma point_variance (q L x : ℕ) :
    (if 2 * q * x ≤ L then L^2 else 0) + 8 * q * L * x ≤ 4 * q ^ 2 * x ^ 2 + 4 * L ^ 2 := by
  split
  · rename_i h
    nlinarith only [Nat.mul_le_mul h h, Nat.mul_le_mul_right L h,
      Nat.mul_le_mul_left (2 * q * x) h]
  · have h : (0 : ℤ) ≤ ((q : ℤ) * x - L)^2 := sq_nonneg _
    rw [zero_add]
    zify
    nlinarith

lemma poor_bound (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hd : 2 ≤ D) (w : V → ℕ) {B : ℕ} (hw : ∀ y, w y ≤ B) :
    #(poor q w : Finset (Dual F V)) * (∑ y, w y) ≤ 8 * q * q ^ D * B := by
  let L := ∑ y, w y
  let X := ∑ a : Dual F V, hit w a
  let Y := ∑ a : Dual F V, hit w a ^ 2
  have h := sum_le_sum (s := univ) (fun a : Dual F V => fun _ => point_variance q L (hit w a))
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,← mul_sum,
    ← mul_sum,sum_const,smul_eq_mul,card_univ,card_dual hq hD] at h
  let P : Finset (Dual F V) := poor q w
  change #P * L ^ 2 + 8 * q * L * X ≤ 4 * q ^ 2 * Y + q ^ D * (4 * L ^ 2) at h
  have h₁ : q * X + q ^ D * w 0 = q ^ D * L := first_moment hq hD hd w
  have h₂ : q ^ 2 * Y ≤ q ^ D * L ^ 2 + q * q ^ D * B * L := second_moment hq hD hd w hw
  have ht : 2 ≤ q := hq ▸ Fintype.one_lt_card
  change #P * L ≤ 8 * q * q ^ D * B
  rcases Nat.eq_zero_or_pos L with hz|hz
  · simp [hz]
  apply Nat.le_of_mul_le_mul_right _ hz
  have h₃ := Nat.mul_le_mul_right (q ^ D * L) (hw 0)
  have h₄ := Nat.mul_le_mul_right (q ^ D * B * L) ht
  nlinarith only [h, h₂, h₃, h₄, congrArg (fun z => z * L) h₁]

end
end OrderedFlags
