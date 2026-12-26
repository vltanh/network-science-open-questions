module

public import IsomerDelay.Progress

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [Fintype V] {P : Graph V → Prop} {n k : ℕ}

theorem Walk.append (left : Walk P n X Y) (right : Walk P k Y Z) :
    Walk P (k+n) X Z := by
  induction left with
  | @stop n X h =>
    clear h
    induction right with
    | stop hx => exact .stop hx
    | step hx w _ ih =>
      rw [Nat.succ_add]
      exact .step hx w ih
  | step hx w _ ih =>
    rw [Nat.add_succ]
    exact .step hx w (ih right)

variable [DecidableEq V] {conn : Prop} {L : Graph V} {r : V → ℕ}

/-- Below a prescribed starting gap, the remaining cost of reaching a smaller band
is linear in the band width divided by the guaranteed per-step decrease. -/
theorem band (x : Fibre L r conn X) (y : Fibre L r conn Y) {u C : ℕ}
    (hu : 0 < u) (hc : C = 2 * Fintype.card V ^ 4)
    (cap : C * gap Y X < C * u + n * u) :
    ∃ Z, Walk (Fibre L r conn) n X Z ∧ Fibre L r conn Z ∧ gap Y Z < u := by
  induction n generalizing X with
  | zero =>
    rw [zero_mul, add_zero] at cap
    exact ⟨X, .stop x, x, lt_of_mul_lt_mul_left' cap⟩
  | succ n ih =>
    by_cases small : gap Y X < u
    · exact ⟨X, .stop x, x, small⟩
    have ne : X ≠ Y := by
      intro e
      rw [e, gap_refl] at small
      contradiction
    obtain ⟨T,t,ok,move,_,dec,low⟩ := advance x y ne
    rw [← hc] at low
    have gain := Nat.mul_le_mul_left C dec
    rw [mul_add] at gain
    rw [Nat.succ_mul] at cap
    obtain ⟨Z,w,h,b⟩ := ih ok (by omega)
    exact ⟨Z, .step x move w, h, b⟩

theorem packet_path (x : Fibre L r conn X) (y : Fibre L r conn Y)
    (bound : gap Y X < 2^k) :
    Walk (Fibre L r conn) ((2 * Fintype.card V ^ 4) * k) X Y := by
  induction k generalizing X with
  | zero =>
    have eq : X = Y := by
      by_contra ne
      have := gap_pos (x.2.2.1.trans y.2.2.1.symm) ne
      rw [pow_zero] at bound
      omega
    subst Y
    exact .stop x
  | succ k ih =>
    by_cases e : X = Y
    · subst Y
      exact .stop x
    let C := 2 * Fintype.card V ^ 4
    have pos := gap_pos (x.2.2.1.trans y.2.2.1.symm) e
    obtain ⟨a,b,_⟩ := exists_pair pos
    have cpos : 0 < C := Nat.mul_pos (by decide)
      (Nat.pow_pos (Fintype.card_pos_iff.mpr ⟨a⟩))
    have cap : C * gap Y X < C * 2^k + C * 2^k := by
      rw [← mul_add, ← mul_two, ← pow_succ]
      exact Nat.mul_lt_mul_of_pos_left bound cpos
    obtain ⟨Z,w,ok,bd⟩ := band x y (Nat.pow_pos (by decide)) rfl cap
    rw [Nat.mul_succ]
    exact w.append (ih ok bd)

/-- A path length bound in terms of the bit length of the initial directed deficit. -/
theorem binary_diameter (x : Fibre L r conn X) (y : Fibre L r conn Y) :
    Walk (Fibre L r conn) ((2 * Fintype.card V ^ 4) * (Nat.log 2 (gap Y X) + 1)) X Y :=
  packet_path x y (Nat.lt_pow_succ_log_self (by decide) _)

end IsomerDelay
