module

public import OddDiameter.Potential

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

namespace Root

variable (R : Root T s t b w)

def Active (_ : Root T s t b w) (v : V) : Prop :=
  T.level v = s+1 ∨ s+t < T.level v ∨ 2 ≤ T.units v

lemma branch_active (hv : Branch G v) : R.Active v :=
  .inr (.inr (le_trans hv (T.units_degree v)))

lemma head_floor (hl : T.level v = s+1) : 4 * (T.unused v : ℤ) ≤ R.fee v := by
  rw [R.fee_head hl]
  have hs := R.hs
  have ht := R.ht
  have he := R.eq
  have hh : 0 ≤ (T.unused v : ℤ) := by omega
  have hx : (s : ℤ)+1 ≤ k := by omega
  unfold discount
  split_ifs with hw
  · have ha : 1 ≤ (T.unused v : ℤ) := by rw [hw]; have := R.paid; omega
    nlinarith
  nlinarith

lemma mid_base (ha : s+2 ≤ T.level v) (hl : T.level v ≤ s+t) :
    (T.units v : ℤ) - 2 + 2*(s : ℤ)*T.unused v - R.discount v ≤ R.fee v := by
  rw [R.fee_mid ha hl]
  have he : 2*(s : ℤ) ≤ 2*(k : ℤ)+1+s-T.level v := by have := R.eq; omega
  have := mul_le_mul_of_nonneg_right he (show 0 ≤ (T.unused v : ℤ) by omega)
  linarith

lemma mid_floor (ha : s+2 ≤ T.level v) (hl : T.level v ≤ s+t) :
    (T.units v : ℤ) - 2 + 2*(T.unused v : ℤ) ≤ R.fee v := by
  apply le_trans _ (R.mid_base ha hl)
  have hs : 1 ≤ (s : ℤ) := by have := R.hs; omega
  have hh : 0 ≤ (T.unused v : ℤ) := by omega
  unfold discount
  split_ifs with hw
  · have ha : 1 ≤ (T.unused v : ℤ) := by rw [hw]; have := R.paid; omega
    nlinarith
  nlinarith

lemma late_plain (hl : s+t < T.level v) (hn : v ≠ w) :
    2*((T.level v : ℤ)-s-t)*load G v + 2*(2*(k : ℤ)+1-T.level v)*T.unused v = R.fee v := by
  rw [R.fee_late hl, discount, ite_eq_right hn, sub_zero]

lemma late_floor (hl : s+t < T.level v) (hn : v ≠ w) :
    2*(load G v : ℤ) ≤ R.fee v ∧
    (T.level v < 2*k+1 → 2*(load G v : ℤ) + 2*(T.unused v : ℤ) ≤ R.fee v) := by
  have hh : 1 ≤ (T.level v : ℤ) - s - t := by omega
  have hp : 0 ≤ 2*(k : ℤ)+1 - T.level v := by have := T.bound v; omega
  have hu : 0 ≤ (T.unused v : ℤ) := by omega
  have hd : 0 ≤ (load G v : ℤ) := by omega
  rw [← R.late_plain hl hn]
  constructor
  · nlinarith
  intro hv
  have : 1 ≤ 2*(k : ℤ)+1-T.level v := by omega
  nlinarith

lemma back_floor (hl : s+1 ≤ T.level w) :
    2 ≤ R.fee w ∧ (R.fee w ≤ 2 → s+t ≤ T.level w ∧
      (T.level w < 2*k+1 → T.unused w = 1)) := by
  have hp : 1 ≤ (T.unused w : ℤ) := by have := R.paid; omega
  have hd : 1 ≤ (load G w : ℤ) := by
    have hb := R.back.branch; unfold Branch at hb; unfold load; omega
  have he := R.eq
  have hs := R.hs
  have ht := R.ht
  by_cases ha : T.level w = s+1
  · have := R.head_floor ha
    omega
  by_cases hb : T.level w ≤ s+t
  · have hu : 2 ≤ (T.units w : ℤ) := by have := units_two (T.cone_self w) R.back.branch; omega
    rw [R.fee_mid (by omega) hb, discount, ite_eq_left rfl]
    have hx : 2*(s : ℤ) ≤ 2*(k : ℤ)+1+s-T.level w := by omega
    constructor
    · nlinarith
    intro hh
    have hy : 2*(k : ℤ)+1+s-T.level w = 2*s := by nlinarith
    have hz : (T.unused w : ℤ) ≤ 1 := by nlinarith
    omega
  rw [R.fee_late (by omega), discount, ite_eq_left rfl]
  have ha' : 1 ≤ (T.level w : ℤ)-s-t := by omega
  have hh : 0 ≤ 2*(k : ℤ)+1-T.level w := by have := T.bound w; omega
  have hq : 2*(k : ℤ)+1 = 2*(s : ℤ)+t := by omega
  constructor
  · nlinarith
  intro hx
  refine ⟨by omega, fun hu => ?_⟩
  have hy : 1 ≤ 2*(k : ℤ)+1-T.level w := by omega
  have hz : (T.unused w : ℤ) ≤ 1 := by nlinarith
  omega

lemma fee_floor (hv : R.Active v) (hl : s+1 ≤ T.level v) :
    0 ≤ R.fee v ∧ (T.level v < 2*k+1 → 0 < T.unused v → 2 ≤ R.fee v) ∧
      (s+t < T.level v → Branch G v → 2 ≤ R.fee v) := by
  by_cases hw : v = w
  · subst v
    have := (R.back_floor hl).1
    omega
  by_cases hh : s+t < T.level v
  · obtain ⟨ha, hb⟩ := R.late_floor hh hw
    refine ⟨by omega, fun h _ => ?_, fun _ h => ?_⟩
    · have := hb h
      omega
    unfold Branch at h
    unfold load at ha
    omega
  by_cases he : T.level v = s+1
  · have := R.head_floor he
    omega
  have := R.mid_floor (by omega) (by omega : T.level v ≤ s+t)
  unfold Active at hv
  omega

lemma inactive (hv : ¬ R.Active v) (hl : s+1 ≤ T.level v) :
    T.units v = 1 ∧ R.score v = 2*(k : ℤ)+2+s-T.level v-2*(T.count v : ℤ) ∧
      0 < R.score v := by
  unfold Active at hv
  have hu : T.units v = 1 := by have := T.units_pos v; omega
  have hw : w ∉ T.cone v := by intro h; have := units_two h R.back.branch; omega
  rw [score, R.outside hw, hu]
  simp [allowance, offset, show ¬ T.level v ≤ s+1 by omega, show T.level v ≤ s+t by omega]
  have := R.one_count hu
  have := R.eq
  omega

end Root

end OddDiameter.Short
