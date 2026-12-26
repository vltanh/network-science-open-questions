module

public import OddDiameter.Short

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

namespace Root

variable (R : Root T s t b w)

noncomputable def discount (_ : Root T s t b w) (v : V) : ℤ :=
  if v = w then 2 * (s : ℤ) - 2 else 0

noncomputable def allowance (_ : Root T s t b w) (ℓ : ℕ) : ℤ :=
  if ℓ ≤ s+1 then 2*k else if ℓ ≤ s+t then 2*(k : ℤ)+2+s-ℓ else 2*(s : ℤ)

noncomputable def offset (_ : Root T s t b w) (ℓ : ℕ) : ℤ :=
  if ℓ ≤ s+1 then 2 else if ℓ ≤ s+t then 0 else 2*((s : ℤ)+t+1-ℓ)

/-- Twice the subtree cost, after reserving the discount at the root predecessor. -/
noncomputable def score (v : V) : ℤ :=
  R.allowance (T.level v) * T.units v - 2 * T.count v + R.offset (T.level v) -
    ∑ z ∈ T.cone v, R.discount z

noncomputable def fee (v : V) : ℤ := R.score v - ∑ z ∈ T.children v, R.score z

lemma fee_sum (v : V) : R.score v = R.fee v + ∑ z ∈ T.children v, R.score z := by
  unfold fee; omega

lemma outside (hv : w ∉ T.cone v) : ∑ z ∈ T.cone v, R.discount z = 0 := by
  simp [discount, hv]

lemma inside (hv : w ∈ T.cone v) : ∑ z ∈ T.cone v, R.discount z = 2*(s : ℤ)-2 := by
  simp [discount, hv]

lemma child_sum (v : V) :
    ∑ z ∈ T.children v, R.score z =
      R.allowance (T.level v + 1) * (T.units v - (T.unused v : ℤ)) -
      2 * ((T.count v : ℤ)-1) +
      (T.children v).card * R.offset (T.level v + 1) -
      ∑ z ∈ T.children v, ∑ y ∈ T.cone z, R.discount y := by
  have ea : (T.units v : ℤ) - T.unused v = ∑ z ∈ T.children v, (T.units z : ℤ) := by
    rw [units_recur R.h T v, Nat.cast_add, Nat.cast_sum]; omega
  have ca : (T.count v : ℤ)-1 = ∑ z ∈ T.children v, (T.count z : ℤ) := by
    rw [T.count_recur v, Nat.cast_add, Nat.cast_sum, Nat.cast_one]; omega
  rw [ea, ca, mul_sum, mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun z hz => by unfold score; rw [next_level hz]

lemma fee_head (hl : T.level v = s+1) :
    R.fee v = 2 * (k : ℤ) * T.unused v - R.discount v := by
  have := R.ht
  unfold fee
  rw [R.child_sum, score, T.cone_sum, hl]
  simp [allowance, offset, show ¬ s+1+1 ≤ s+1 by omega, show s+1+1 ≤ s+t by omega]
  ring

lemma fee_mid (ha : s+2 ≤ T.level v) (hl : T.level v ≤ s+t) :
    R.fee v = (T.units v : ℤ) - 2 + (2*(k : ℤ)+1+s-T.level v)*T.unused v - R.discount v := by
  have ha' : R.allowance (T.level v) = 2*(k : ℤ)+2+s-T.level v := by
    simp [allowance, hl, show ¬ T.level v ≤ s+1 by omega]
  have ha'' : R.allowance (T.level v + 1) = 2*(k : ℤ)+1+s-T.level v := by
    unfold allowance
    split_ifs <;> have := R.eq <;> omega
  have ho : R.offset (T.level v) = 0 := by
    simp [offset, hl, show ¬ T.level v ≤ s+1 by omega]
  have ho' : R.offset (T.level v + 1) = 0 := by unfold offset; split_ifs <;> omega
  unfold fee
  rw [R.child_sum, score, T.cone_sum, ha', ha'', ho, ho']
  ring

lemma fee_late (hl : s+t < T.level v) :
    R.fee v = 2*((T.level v : ℤ)-s-t)*load G v + 2*(2*(k : ℤ)+1-T.level v)*T.unused v -
    R.discount v := by
  have hx : ((T.children v).card : ℤ) = load G v + 1 - (T.unused v : ℤ) := by
    have := T.slots v
    have := R.h.load_add v
    omega
  have he : 2*(k : ℤ)+1=2*(s : ℤ)+t := by have := R.eq; omega
  have := R.ht
  unfold fee
  rw [R.child_sum, score, T.cone_sum, hx, he]
  simp [allowance, offset, show ¬ T.level v ≤ s+1 by omega,
    show ¬ T.level v + 1 ≤ s+1 by omega, show ¬ T.level v ≤ s+t by omega,
    show ¬ T.level v + 1 ≤ s+t by omega]
  ring

end Root

end OddDiameter.Short
