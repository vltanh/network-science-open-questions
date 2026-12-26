module

public import OddDiameter.Fees

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

namespace Root

variable (R : Root T s t b w)

lemma nonneg (hl : s+1 ≤ T.level v) : 0 ≤ R.score v := by
  induction hv : T.count v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    by_cases ha : R.Active v
    · rw [R.fee_sum v]
      refine add_nonneg (R.fee_floor ha hl).1 (sum_nonneg ?_)
      intro z hz
      exact ih (T.count z) (by rw [← hv]; exact count_lt hz) (by rw [next_level hz]; omega) rfl
    exact (R.inactive ha hl).2.2.le

lemma child_nonneg (hl : s+1 ≤ T.level v) (hz : z ∈ T.children v) : 0 ≤ R.score z :=
  R.nonneg (by rw [next_level hz]; omega)

lemma fee_le (hl : s+1 ≤ T.level v) : R.fee v ≤ R.score v :=
  le_trans (le_add_of_nonneg_right (sum_nonneg (fun _ hz => R.child_nonneg hl hz))) (R.fee_sum v).ge

lemma child_le (hl : s+1 ≤ T.level v) (hz : z ∈ T.children v) :
    R.fee v + R.score z ≤ R.score v :=
  le_trans (add_le_add_right (single_le_sum (f := R.score) (fun _ h => R.child_nonneg hl h) hz) _)
    (R.fee_sum v).ge

lemma down_units (hl : s+1 ≤ T.level v) (hz : z ∈ T.cone v) (hu : 2 ≤ T.units z) :
    R.score z ≤ R.score v := by
  induction hv : T.count v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    by_cases he : z = v
    · rw [he]
    obtain ⟨y, hy, hm⟩ := cone_split hz he
    have hh := ih (T.count y) (by rw [← hv]; exact count_lt hy) (v := y)
      (by rw [next_level hy]; omega) hm rfl
    have ha : R.Active v := .inr (.inr (hu.trans (units_le hz)))
    have := (R.fee_floor ha hl).1
    have := R.child_le hl hy
    omega

lemma down (hl : s+1 ≤ T.level v) (hz : z ∈ T.cone v) (hb : Branch G z) :
    R.score z ≤ R.score v := R.down_units hl hz (le_trans hb (T.units_degree z))

lemma paid_score (hl : s+1 ≤ T.level v) (hw : w ∈ T.cone v) :
    2 ≤ R.score v := by
  have ht := R.down hl hw R.back.branch
  have h := le_trans hl (cone_le hw)
  exact le_trans (R.back_floor h).1 ((R.fee_le h).trans ht)

lemma score_head (hl : T.level v = s+1) :
    R.score v = 2*(k : ℤ)*T.units v - 2*T.count v + 2 -
      ∑ z ∈ T.cone v, R.discount z := by
  simp [score, allowance, offset, hl]

lemma even_head (hl : T.level v = s+1) (hp : R.score v ≠ 0) : 2 ≤ R.score v := by
  have := R.nonneg hl.ge
  rw [R.score_head hl] at *
  by_cases hw : w ∈ T.cone v
  · rw [R.inside hw, mul_assoc] at *
    omega
  rw [R.outside hw, mul_assoc] at *
  omega

lemma zero_active (hl : s+1 ≤ T.level v) (hv : R.score v = 0) : R.Active v := by
  by_contra hn
  have := (R.inactive hn hl).2.2
  omega

lemma zero_fee (hl : s+1 ≤ T.level v) (hv : R.score v = 0) : R.fee v = 0 :=
  le_antisymm ((R.fee_le hl).trans hv.le) (R.fee_floor (R.zero_active hl hv) hl).1

lemma zero_unused (hl : s+1 ≤ T.level v) (hv : R.score v = 0) (hh : T.level v < 2*k+1) :
    T.unused v = 0 := by
  have := (R.fee_floor (R.zero_active hl hv) hl).2.1 hh
  have := R.zero_fee hl hv
  omega

lemma zero_child (hl : s+1 ≤ T.level v) (hv : R.score v = 0) (hy : y ∈ T.children v) :
    R.score y = 0 := by
  have := R.zero_fee hl hv
  have := R.child_le hl hy
  have := R.child_nonneg hl hy
  omega

lemma zero_late (hl : s+t < T.level v) (hv : R.score v = 0) : ¬ Branch G v := by
  have hh : s+1 ≤ T.level v := by have := R.ht; omega
  intro hb
  have := (R.fee_floor (R.branch_active hb) hh).2.2 hl hb
  have := R.fee_le hh
  omega

lemma zero_mid (ha : s+2 ≤ T.level v) (hl : T.level v ≤ s+t) (hv : R.score v = 0) :
    T.units v = 2 := by
  have hh := R.zero_active (by omega) hv
  unfold Active at hh
  have := R.mid_floor ha hl
  have := R.fee_le (by omega : s+1 ≤ T.level v)
  omega

end Root

end OddDiameter.Short
