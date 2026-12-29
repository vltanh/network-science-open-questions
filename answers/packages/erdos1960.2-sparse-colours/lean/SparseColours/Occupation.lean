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
  R : ℕ
  W : Graph V → ℝ
  ha : 1 ≤ A
  hL : L * (2 / (Fintype.card V : ℝ)) ≤ A
  hw : Monotone W
  h0 : 0 ≤ W 0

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

/-- Use the same weight at all levels up to the target budget. -/
def D (r : ℕ) (x : Graph V) : ℝ := if r ≤ p.R then p.W x else 0

def bill (r : ℕ) (x : Graph V) := activity p.q r x * p.D r x

def M : ℝ := (range (p.L+1)).sup' (by simp) (fun r => mass p.L (p.bill r))

lemma mono (r : ℕ) : Monotone (p.D r) := by
  intro x y h
  unfold D
  split
  · exact p.hw h
  · exact le_rfl

lemma D_zero (r : ℕ) : p.D r 0 ≤ p.W 0 := by
  unfold D
  split
  · exact le_rfl
  · exact p.h0

lemma D_nn (r : ℕ) (x : Graph V) : 0 ≤ p.D r x := by
  unfold D
  split
  · exact p.h0.trans (p.hw (by simp))
  · exact le_rfl

lemma D_step (r : ℕ) (x : Graph V) : p.D r x ≤ p.D (r-1) x := by
  by_cases h : r ≤ p.R
  · simp [D,h,show r-1 ≤ p.R by omega]
  · rw [D,ite_eq_right h]
    exact p.D_nn _ _

lemma bill_nn (r : ℕ) (x : Graph V) : 0 ≤ p.bill r x :=
  mul_nonneg (activity_nonneg _ _ _) (p.D_nn r x)

lemma M_nn : 0 ≤ p.M :=
  le_trans (mass_nonneg p.L (p.bill_nn 0)) (le_sup' (fun r => mass p.L (p.bill r))
    (mem_range.mpr (Nat.succ_pos p.L)))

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

def paid (r : ℕ) (x : Graph V) : ℝ := if opt p.q x ≤ r then p.D r x else 0

lemma paid_nn (r : ℕ) (x : Graph V) : 0 ≤ p.paid r x := by
  unfold paid
  split
  · exact p.D_nn r x
  · exact le_rfl

def inc (r : ℕ) (x : Graph V) (e : Pair V) :=
  if opt p.q (e ::ₘ x) ≤ r then p.D r (e ::ₘ x) - p.D r x else 0

lemma inc_nn (r : ℕ) (x : Graph V) (e : Pair V) : 0 ≤ p.inc r x e := by
  unfold inc
  split
  · exact sub_nonneg.mpr (p.mono r (Multiset.le_cons_self _ _))
  · exact le_rfl

def variation := mass (p.L-1) (fun x => avg (p.inc p.R x))

def Q := p.W 0 + p.variation

lemma var_nn : 0 ≤ p.variation :=
  mass_nonneg _ (fun x => avg_nonneg (p.inc_nn _ x))

lemma Q_nn : 0 ≤ p.Q := add_nonneg p.h0 p.var_nn

lemma inc_step (r : ℕ) :
    mass (p.L-1) (fun x => avg (p.inc r x)) ≤ p.variation := by
  apply mass_le
  intro x
  apply avg_le
  intro e
  by_cases h : opt p.q (e ::ₘ x) ≤ r ∧ r ≤ p.R
  · simp [inc,D,h.1,h.2,h.1.trans h.2]
  · have hh : p.inc r x e = 0 := by
      unfold inc
      split
      · rename_i he
        simp [D,show ¬ r ≤ p.R from fun hr => h ⟨he,hr⟩]
      · rfl
    rw [hh]
    exact p.inc_nn _ _ _

lemma paid_step (r : ℕ) (x : Graph V) :
    (avg fun e => p.paid r (e ::ₘ x)) - p.paid r x ≤ avg (p.inc r x) := by
  let _ := pair_nonempty p.hn
  have h (e : Pair V) : p.paid r (e ::ₘ x) - p.paid r x ≤ p.inc r x e := by
    by_cases he : opt p.q (e ::ₘ x) ≤ r
    · simp [paid,inc,he,(opt_mono p.q (Multiset.le_cons_self x e)).trans he]
    · rw [paid,ite_eq_right he,inc,ite_eq_right he]
      exact sub_nonpos.mpr (p.paid_nn _ _)
  simpa only [avg_sub,avg_const] using avg_le h

lemma base_bound (r : ℕ) : mass p.L (p.paid r) ≤ p.L * p.Q := by
  refine (sum_le_sum (s := range p.L) (g := fun _ => p.Q) ?_).trans_eq (by simp)
  intro m hm
  have h := (mass_le m (p.paid_step r)).trans ((mass_mono
    (fun x => avg_nonneg (p.inc_nn r x)) (show m ≤ p.L-1 by
      have := mem_range.mp hm
      omega)).trans (p.inc_step r))
  rw [telescope] at h
  have h' : p.paid r 0 ≤ p.W 0 := by
    unfold paid
    split
    · exact p.D_zero r
    · exact p.h0
  unfold Q
  linarith only [h,h']

end Frame

end SparseColours.Occ
