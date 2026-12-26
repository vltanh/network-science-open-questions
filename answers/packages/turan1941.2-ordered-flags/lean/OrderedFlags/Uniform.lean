module

public import OrderedFlags.Criterion

@[expose] public section

namespace OrderedFlags

open Finset

open Module

private lemma half_pow {a : ℕ} (ha : 0 < a) :
    (2*a)^a ≤ 2 * (2*a-1)^a := by
  have aux (i : ℕ) (hi : i ≤ a) :
      (2*a-i)*(2*a)^i ≤ 2*a*(2*a-1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h : (2*a-(i+1))*(2*a) ≤ (2*a-i)*(2*a-1) := by
        nlinarith only [Nat.sub_add_cancel (show i+1 ≤ 2*a by omega),
          Nat.sub_add_cancel (show i ≤ 2*a by omega),
          Nat.sub_add_cancel (show 1 ≤ 2*a by omega),show 0 ≤ i by omega]
      rw [pow_succ',pow_succ,← mul_assoc,← mul_assoc (2*a)]
      calc
        _ ≤ (2*a-i)*(2*a-1)*(2*a)^i := Nat.mul_le_mul_right _ h
        _ = (2*a-i)*(2*a)^i*(2*a-1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))
  have hh := aux a le_rfl
  rw [show 2*a-a=a by omega, mul_comm 2 a, mul_assoc] at hh
  rw [mul_comm a 2] at hh
  exact Nat.le_of_mul_le_mul_left hh ha

private lemma step_pow (a : ℕ) : (a+1)^a ≤ 4 * a^a := by
  rcases Nat.eq_zero_or_pos a with h|h
  · simp [h]
  have ha : (a+1)*(2*a-1)^2 ≤ a*(2*a)^2 := by
    generalize he : 2*a-1 = b
    have hb : b+1 = 2*a := by omega
    rw [← hb]
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2*a) (show 0 < 2*a-1 by omega))
  rw [pow_mul,← mul_pow]
  calc
    _ ≤ (a*(2*a)^2)^a := Nat.pow_le_pow_left ha _
    _ = a^a*((2*a)^a)^2 := by rw [mul_pow,← pow_mul,mul_comm 2 a,pow_mul]
    _ ≤ a^a*(2*(2*a-1)^a)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (half_pow h) _)
    _ = _ := by
      rw [show ((2*a-1)^2)^a = ((2*a-1)^a)^2 by rw [← pow_mul,← pow_mul]; congr 1; omega]
      ring

lemma choose_bound (n t : ℕ) : n.choose t * t^t ≤ (4*n)^t := by
  have hh (k : ℕ) : k^k ≤ 4^k * k.factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,Nat.factorial_succ]
      calc
        _ ≤ 4*k^k*(k+1) := Nat.mul_le_mul_right _ (step_pow k)
        _ ≤ 4*(4^k*k.factorial)*(k+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
        _ = _ := by ring
  calc
    _ ≤ n.choose t * (4^t * t.factorial) := Nat.mul_le_mul_left _ (hh _)
    _ = 4^t * (t.factorial * n.choose t) := by ring
    _ ≤ 4^t * n^t := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = _ := (mul_pow _ _ _).symm

lemma budget_bound {D m t q : ℕ} (hD : 2 ≤ D) (hm : 0 < m)
    (hq : q = 2 ^ m) (ht : 16 * q * m ^ 2 * D ≤ t) :
    (2 ^ D * q ^ D) ^ (8 * q * m * D) * (8 * 2 ^ D * (D + 1)^2 * q ^ D)^t ≤
      (2 ^ (6*D) * q ^ D) ^ t := by
  have ha : (2^D * q^D)^(8*q*m*D) ≤ (2^D)^t := by
    conv_lhs => rw [show q^D=2^(m*D) by rw [hq,pow_mul],← pow_add,← pow_mul]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h : m+1 ≤ 2*m := by omega
    calc
      _ = 8 * q * m * D * D * (m+1) := by ring
      _ ≤ 8 * q * m * D * D * (2*m) := Nat.mul_le_mul_left _ h
      _ = D*(16*q*m^2*D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have hd : D+1 ≤ 2 ^ D := Nat.lt_two_pow_self
  have hb : 8 * 2 ^ D * (D+1)^2 * q ^ D ≤ 2 ^ (5*D) * q ^ D := by
    have hh : 8 ≤ 2 ^ (2*D) := Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) (by omega)
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ hh) (Nat.pow_le_pow_left hd 2)).trans ?_
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.mul_le_mul ha (Nat.pow_le_pow_left hb t)).trans_eq ?_
  rw [← mul_pow,← mul_assoc,← pow_add,show D+5*D=6*D by omega]

lemma good_order {D q n t : ℕ} (hD : 2 ≤ D) (hq : 2 ≤ q) (ht : 0 < t)
    (hn : 2 ^ (8 * D) * n ≤ t * q ^ (D - 1)) :
    4 * n * (2 ^ (6*D) * q ^ D) < (q ^ D - 1) * q ^ (D - 1) * t := by
  have hqD : 2 ≤ q ^ D := le_trans hq (Nat.le_self_pow (by omega : D ≠ 0) _)
  have pos : 0 < q := by omega
  have hp : 0 < t * q ^ (D - 1) := by positivity
  have hr : 2 ^ (8*D) = 2 ^ (2*D) * 2 ^ (6*D) := by
    rw [← pow_add,show 2*D+6*D=8*D by omega]
  rw [hr] at hn
  have h16 : 16 ≤ 2 ^ (2*D) :=
    Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)
  have hh := (Nat.mul_le_mul_right n (Nat.mul_le_mul_right (2^(6*D)) h16)).trans hn
  have hl : 4*n*2^(6*D)*2 < t*q^(D-1) := by nlinarith only [hp,hh]
  calc
    _ ≤ 4 * n * (2^(6*D) * (2*(q^D-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 4*n*2^(6*D)*2 * (q^D-1) := by ring
    _ < t*q^(D-1) * (q^D-1) := Nat.mul_lt_mul_of_pos_right hl (by omega)
    _ = _ := by ring

theorem uniform_bound {D m t n : ℕ} (hD : 2 ≤ D) (hm : 0 < m)
    (ht : 16 * 2 ^ m * m ^ 2 * D ≤ t)
    (hn : 2 ^ (8 * D) * n ≤ t * (2 ^ m) ^ (D - 1)) :
    Counterexample (D + 1) t n := by
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  let q := 2 ^ m
  have hq : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ hm.ne'
  have hd : finrank F (Fin D → F) = D := by simp
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  apply finite_criterion hq hd hD (show q ≤ 2^m from le_rfl)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (budget_bound hD hm rfl ht)) ?_
  apply Nat.lt_of_mul_lt_mul_right (a := t^t)
  have hh := Nat.pow_lt_pow_left (good_order hD (show 2 ≤ q from hq ▸ Fintype.one_lt_card) hp hn) hp.ne'
  calc
    _ = n.choose t * t^t * (2 ^ (6*D) * q ^ D) ^ t := by ring
    _ ≤ (4*n)^t * (2 ^ (6*D) * q ^ D) ^ t := Nat.mul_le_mul_right _ (choose_bound _ _)
    _ < _ := by rw [← mul_pow,← mul_pow]; exact hh

end OrderedFlags
