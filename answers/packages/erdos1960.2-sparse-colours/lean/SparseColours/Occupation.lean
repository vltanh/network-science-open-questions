module

public import SparseColours.ReverseWeight
public import SparseColours.Locks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

abbrev Graph (V : Type) [Fintype V] := Multiset (Pair V)

/-- The sums include every prefix of length less than L. A bounds the expected
number of appearances of a fixed vertex in L draws. -/
structure Frame (V : Type) [Fintype V] where
  hn : 2 ≤ Fintype.card V
  q : ℕ
  hq : 3 ≤ q
  L : ℕ
  A : ℝ
  t : ℝ
  ha : 1 ≤ A
  hL : L * (2 / (Fintype.card V : ℝ)) ≤ A
  ht : 0 ≤ t

namespace Frame

variable (p : Frame V) {r j : ℕ}

instance : NeZero p.q := ⟨by have := p.hq; omega⟩

lemma apos : 0 < p.A := zero_lt_one.trans_le p.ha

include p in
lemma npos : (0:ℝ) < Fintype.card V := by
  have := p.hn
  exact_mod_cast show 0 < Fintype.card V by omega

include p in
lemma n2 : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast p.hn

include p in
lemma inhabited : Nonempty V := Fintype.card_pos_iff.mp (by have := p.hn; omega)

def D (r : ℕ) := weight (E := Pair V) (fun x => p.t * stage p.q r x)

def bill (r : ℕ) (x : Graph V) := activity p.q r x * p.D r x

def M : ℝ := (range (p.L+1)).sup' (by simp) (fun r => mass p.L (p.bill r))

def Q : ℝ := 1 + p.t * p.M

lemma mono (r : ℕ) : Monotone (p.D r) :=
  weight_mono (fun _ _ h => mul_le_mul_of_nonneg_left (stage_mono p.q r h) p.ht)
    (fun x => mul_nonneg p.ht (stage_nonneg p.q r x))

@[simp] lemma D_zero (r : ℕ) : p.D r 0 = 1 := rfl

lemma D_ge (r : ℕ) (x : Graph V) : 1 ≤ p.D r x :=
  p.D_zero r ▸ p.mono r (show (0 : Graph V) ≤ x by simp)

lemma D_nn (r : ℕ) (x : Graph V) : 0 ≤ p.D r x := zero_le_one.trans (p.D_ge r x)

lemma D_low {x : Graph V} (h : opt p.q x < r) : p.D r x = 1 := by
  apply weight_eq_one
  intro y hy
  have hh := (opt_mono p.q hy).trans_lt h
  simp [stage, hh]

lemma D_eq {x : Graph V} (h : opt p.q x ≤ r) :
    p.D r x = weight (fun y => p.t * activity p.q r y) x := by
  apply weight_congr
  intro y hy
  simp [activity, feasible,(opt_mono p.q hy).trans h]

lemma bill_nn (r : ℕ) (x : Graph V) : 0 ≤ p.bill r x :=
  mul_nonneg (activity_nonneg _ _ _) (p.D_nn r x)

lemma bill_eq (r : ℕ) (x : Graph V) :
    p.bill r x = activity p.q r x * weight (fun y => p.t * activity p.q r y) x := by
  by_cases h : opt p.q x ≤ r
  · rw [bill,p.D_eq h]
  · simp [bill,activity,feasible,h]

lemma M_nn : 0 ≤ p.M :=
  le_trans (mass_nonneg p.L (p.bill_nn 0)) (le_sup' (fun r => mass p.L (p.bill r))
    (mem_range.mpr (Nat.succ_pos p.L)))

lemma Q_ge : 1 ≤ p.Q := le_add_of_nonneg_right (mul_nonneg p.ht p.M_nn)

lemma Q_nn : 0 ≤ p.Q := zero_le_one.trans p.Q_ge

lemma M_attained : ∃ r, p.M = mass p.L (p.bill r) := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (s := range (p.L+1)) (by simp)
    (fun r => mass p.L (p.bill r))
  exact ⟨i,hi⟩

lemma opt_le_card (x : Graph V) : opt p.q x ≤ x.card := by
  induction x using Multiset.induction_on with
  | empty =>
    have hh := opt_le p.q (0 : Graph V) (fun _ => 0)
    simpa [cost] using hh
  | cons e x ih =>
    rw [Multiset.card_cons]
    exact (opt_succ p.q x e).trans (Nat.add_le_add_right ih _)

lemma bill_bound (r : ℕ) : mass p.L (p.bill r) ≤ p.M := by
  by_cases h : r ≤ p.L
  · exact le_sup' (fun i => mass p.L (p.bill i)) (mem_range.mpr (Nat.lt_succ_of_le h))
  · have h0 : mass p.L (p.bill r) = mass p.L (fun _ : Graph V => 0) := by
      apply mass_congr
      intro x hx
      have ht := p.opt_le_card x
      simp [bill, active_at, show opt p.q x ≠ r by omega]
    rw [h0,mass_zero]
    exact p.M_nn

lemma active_empty : active p.q (0 : Graph V) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  apply identify_fails p.q p.hq _ u hu
  exact ⟨fun _ => 0, 0, by simp [dropAt,cost], by simp⟩

lemma initial (r : ℕ) : activity p.q r (0 : Graph V) = 0 := by
  simp [active_at,fraction,p.active_empty]

lemma weight_bound (r : ℕ) {m : ℕ} (hm : m < p.L) :
    draws (weight (fun y => p.t * activity p.q r y)) m (0 : Graph V) ≤ p.Q := by
  let _ := pair_nonempty p.hn
  have hh := draws_product_bound (fun y : Graph V => p.t * activity p.q r y)
    (by simp [p.initial]) m
  simp only [mul_assoc, ← p.bill_eq, mass_mul] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((mass_mono (p.bill_nn r) hm).trans (p.bill_bound r)) p.ht))

lemma exponential (r : ℕ) {m : ℕ} (hm : m < p.L) :
    avg (fun ω : Fin m → Pair V => Real.exp (p.t * total (activity p.q r) 0 ω)) ≤ p.Q := by
  have hw := total_weight (fun y : Graph V => p.t * activity p.q r y)
    (by simp [p.initial]) m
  simp only [total,← mul_sum] at hw
  unfold total
  rw [hw]
  exact p.weight_bound r hm

def paid (r : ℕ) (x : Graph V) : ℝ := if opt p.q x ≤ r then p.D r x else 0

lemma paid_nn (r : ℕ) (x : Graph V) : 0 ≤ p.paid r x := by
  unfold paid
  split
  · exact p.D_nn r x
  · exact le_rfl

lemma base_bound (r : ℕ) : mass p.L (p.paid r) ≤ p.L * p.Q := by
  have h : ∀ x : Graph V, p.paid r x ≤ weight (fun y => p.t * activity p.q r y) x := by
    intro x
    unfold paid
    split
    · exact (p.D_eq (by assumption)).le
    · exact weight_nonneg _ _
  refine (mass_le p.L h).trans ?_
  unfold mass
  exact (sum_le_sum (fun m hm => p.weight_bound r (mem_range.mp hm))).trans_eq
    (by simp)

def inc (r : ℕ) (x : Graph V) (e : Pair V) :=
  if opt p.q (e ::ₘ x) ≤ r then p.D r (e ::ₘ x) - p.D r x else 0

lemma inc_nn (r : ℕ) (x : Graph V) (e : Pair V) : 0 ≤ p.inc r x e := by
  unfold inc
  split
  · exact sub_nonneg.mpr (p.mono r (Multiset.le_cons_self _ _))
  · exact le_rfl

lemma inc_bound (r : ℕ) (x : Graph V) :
    mark (p.inc r) x ≤ (x.card:ℝ) * (p.t * p.bill r x) := by
  by_cases h : opt p.q x ≤ r
  · have he : mark (p.inc r) x =
        mark (fun y e => p.D r (e ::ₘ y) - p.D r y) x := by
      apply mark_congr
      intro y e hy
      simp [inc,hy,h]
    rw [he]
    have hh := weight_deficit (fun y => p.t * stage p.q r y) x
    simpa only [D,bill,activity,feasible,ite_eq_left h,mul_one,mul_assoc] using hh
  · have he : mark (p.inc r) x = mark (fun _ _ => 0) x := by
      apply mark_congr
      intro y e hy
      simp [inc,hy,h]
    rw [he,mark_full (fun _ => 0)]
    simp [bill,activity,feasible,h]

lemma inc_step (r : ℕ) :
    mass (p.L-1) (fun x => avg (p.inc r x)) ≤ p.t * p.M := by
  have hh (m : ℕ) :
      draws (fun x => avg (p.inc r x)) m 0 ≤ draws (fun x => p.t * p.bill r x) (m+1) 0 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m+1:ℝ))
    rw [← draws_mark,← draws_mul]
    refine (draws_le (p.inc_bound r) _ _).trans_eq ?_
    refine draws_congr _ _ fun y hy => ?_
    simp only [hy,Multiset.card_zero,zero_add,Nat.cast_succ]
  have h := sum_le_sum (s := range (p.L-1)) fun m _ => hh m
  let f := fun x => p.t * p.bill r x
  have hs : 0 ≤ f 0 := mul_nonneg p.ht (p.bill_nn r _)
  have hb : mass p.L f ≤ p.t * p.M := by
    rw [show mass p.L f = p.t * mass p.L (p.bill r) from mass_mul _ _ _]
    exact mul_le_mul_of_nonneg_left (p.bill_bound r) p.ht
  refine h.trans (le_trans ?_ hb)
  cases hl : p.L with
  | zero => simp [mass]
  | succ L =>
    rw [Nat.succ_sub_one,mass,sum_range_succ',draws]
    exact le_add_of_nonneg_right hs

end Frame

end SparseColours.Occ
