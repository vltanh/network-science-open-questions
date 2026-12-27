module

public import Mathlib.Algebra.GCDMonoid.Multiset
public import Mathlib.Data.Multiset.Lattice
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Algebra.Order.Monoid.Multiset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Max

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


/-- A triangle of positive integer weights with pendant bundles attached. -/
inductive Triangle : Multiset ℕ → Prop
  | core (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      Triangle ((a+b) ::ₘ (b+c) ::ₘ (c+a) ::ₘ 0)
  | leaf {s : Multiset ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
      (t : Triangle (y ::ₘ s)) : Triangle (x ::ₘ (x+y) ::ₘ s)

/-- Local strictness excludes a vertex meeting every edge. -/
def Strict (s : Multiset ℕ) : Prop := ∀ x ∈ s, 0 < x ∧ 2*x < s.sum

/-- A common divisor of a degree multiset. -/
def Divides (g : ℕ) (s : Multiset ℕ) : Prop := ∀ x ∈ s, g ∣ x

/-- At scale g, the sum is at least 2n-3 and cannot equal 2n-2. -/
def Room (s : Multiset ℕ) (g : ℕ) : Prop :=
  2*s.card*g ≤ s.sum + 3*g ∧ s.sum + 2*g ≠ 2*s.card*g

def Budget (s : Multiset ℕ) : Prop := ∀ g, 0 < g → Divides g s → Room s g

/-- The common hub edge has weight p, with i and j equal leaves on its sides. -/
def Blocked (s : Multiset ℕ) : Prop :=
  ∃ a p i j : ℕ, 0 < a ∧ 0 < p ∧ 0 < i ∧ 0 < j ∧
    s = (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a

def Test (s : Multiset ℕ) : Prop :=
  3 ≤ s.card ∧ 2 ∣ s.sum ∧ Strict s ∧ Budget s ∧ ¬Blocked s

variable {s t : Multiset ℕ} {x y a b g : ℕ}

@[simp] theorem divides_cons : Divides g (x ::ₘ s) ↔ g ∣ x ∧ Divides g s := by
  simp [Divides]

@[simp] theorem divides_zero : Divides g 0 := by
  simp [Divides]

theorem Divides.sum (h : Divides g s) : g ∣ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z t ih =>
    simp only [divides_cons] at h
    simpa only [sum_cons] using Nat.dvd_add h.1 (ih h.2)

theorem card_mul_le {s : Multiset ℕ} {x : ℕ} (h : ∀ z ∈ s, x ≤ z) :
    s.card*x ≤ s.sum := by
  simpa using card_nsmul_le_sum h

theorem next_multiple (h : g ∣ x) (hx : 0 < x) (hxg : g ≠ x) : 2*g ≤ x := by
  obtain ⟨u, rfl⟩ := h
  have hu : 2 ≤ u := by
    by_contra! hw
    interval_cases u <;> simp_all
  simpa [mul_comm] using Nat.mul_le_mul_left g hu

theorem exists_head (h : 0 < s.card) : ∃ x t, s = x ::ₘ t := by
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero (card_pos.mp h)
  exact ⟨x, exists_cons_of_mem hx⟩

theorem take_min (h : 0 < s.card) :
    ∃ x t, s = x ::ₘ t ∧ ∀ z ∈ t, x ≤ z := by
  have hs : s.toFinset.Nonempty := by
    obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp h)
    exact ⟨z, mem_toFinset.mpr hz⟩
  let x := s.toFinset.min' hs
  have hx : x ∈ s := mem_toFinset.mp (Finset.min'_mem _ hs)
  obtain ⟨t,ht⟩ := exists_cons_of_mem hx
  refine ⟨x,t,ht,fun z hz => Finset.min'_le _ _ (mem_toFinset.mpr ?_)⟩
  rw [ht]
  exact mem_cons_of_mem hz

theorem take_max (h : 0 < s.card) :
    ∃ x t, s = x ::ₘ t ∧ ∀ z ∈ t, z ≤ x := by
  have hs : s.toFinset.Nonempty := by
    obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp h)
    exact ⟨z, mem_toFinset.mpr hz⟩
  let x := s.toFinset.max' hs
  have hx : x ∈ s := mem_toFinset.mp (Finset.max'_mem _ hs)
  obtain ⟨t,ht⟩ := exists_cons_of_mem hx
  refine ⟨x,t,ht,fun z hz => Finset.le_max' _ _ (mem_toFinset.mpr ?_)⟩
  rw [ht]
  exact mem_cons_of_mem hz

end SeparableParts
