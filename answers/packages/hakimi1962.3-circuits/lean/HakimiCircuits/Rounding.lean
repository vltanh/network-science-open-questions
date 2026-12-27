module

public import HakimiCircuits.Matrix
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits


/-- Squared geometric mean of a balanced split, floored at one. -/
def weight (d : ℕ) := max 1 (d * d / 4)

theorem one_weight (d : ℕ) : 1 ≤ weight d := le_max_left _ _

theorem weight_mono {a b : ℕ} (h : a ≤ b) : weight a ≤ weight b :=
  max_le_max le_rfl (Nat.div_le_div_right (Nat.mul_le_mul h h))

theorem weight_split (n l : ℕ) : l*n ≤ weight (n+l) := by
  have : 4*(l*n) ≤ (n+l)*(n+l) := by nlinarith [sq_nonneg ((n:ℤ) - l)]
  unfold weight
  omega

theorem weight_growth (n l : ℕ) (h : n+l ≠ 2 ∨ n ≠ 1) :
    2 * weight n + l*n ≤ 2 * weight (n+l) := by
  by_cases hl : l=0
  · simp [hl]
  by_cases hn : n=0
  · simp [hn,show weight 0=1 from rfl,one_weight]
  by_cases hn1 : n=1
  · subst n
    by_cases hl2 : l=2
    · subst l; decide
    have hg : 3 ≤ l := by omega
    have hq : 4 + 2*l + 3 ≤ (1+l)*(1+l) := by nlinarith
    rw [show weight 1=1 from rfl]
    unfold weight
    simp only [mul_one]
    omega
  have h2 : 2 ≤ n := by omega
  have hsq : 4 ≤ n*n := by nlinarith
  have hwt : weight n = n*n / 4 := by unfold weight; omega
  rw [hwt]
  unfold weight
  by_cases he : l=1
  · subst l
    set a := n/2
    rcases (show n=2*a ∨ n=2*a+1 by omega) with he | he
    · have h1 : n*n = 4*(a*a) := by rw [he]; ring
      have h2' : (n+1)*(n+1) = 4*(a*a+a)+1 := by rw [he]; ring
      omega
    · have h1 : n*n = 4*(a*a+a)+1 := by rw [he]; ring
      have h2' : (n+1)*(n+1) = 4*(a*a+a+a+1) := by rw [he]; ring
      omega
  have hk : 2 ≤ l := by omega
  have hq : n*n + 2*(l*n) + 3 ≤ (n+l)*(n+l) := by nlinarith
  omega

def marked (V : Finset ℕ) (a b : ℕ → ℕ) : ℕ :=
  ∑ i ∈ V, a i * ∏ j ∈ V.erase i, b j

theorem marked_insert {V : Finset ℕ} {i : ℕ} (h : i ∉ V) (a b : ℕ → ℕ) :
    marked (insert i V) a b = a i * V.prod b + b i * marked V a b := by
  unfold marked
  rw [sum_insert h,erase_insert h,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hne := ne_of_mem_of_not_mem hj h
  rw [erase_insert_of_ne hne.symm,prod_insert (by simp [h])]
  ring

theorem marked_bound (V : Finset ℕ) (a b c : ℕ → ℕ)
    (ha : ∀ i ∈ V, a i ≤ c i)
    (hb : ∀ i ∈ V, 2*b i+a i ≤ 2*c i) :
    marked V a b ≤ V.prod c ∧
    2 * V.prod b + marked V a b ≤ 2 * V.prod c := by
  induction V using Finset.induction_on with
  | empty => simp [marked]
  | @insert i V hi ih =>
    have ai := ha i (mem_insert_self i V)
    have bi := hb i (mem_insert_self i V)
    obtain ⟨hu,hv⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj => hb j (mem_insert_of_mem hj))
    rw [marked_insert hi,prod_insert hi,prod_insert hi]
    have hc : V.prod b ≤ V.prod c := by omega
    have hbc : b i ≤ c i := by omega
    constructor
    · by_cases h : a i ≤ 2*b i
      · nlinarith [Nat.mul_le_mul_left (a i) hv, Nat.mul_le_mul_right (V.prod c) bi,
          Nat.mul_le_mul (show a i ≤ 2*b i from h) hu]
      · nlinarith [Nat.mul_le_mul_left (b i) hv, Nat.mul_le_mul_right (V.prod c) ai,
          Nat.mul_le_mul (show 2*b i ≤ a i by omega) hc]
    · nlinarith [Nat.mul_le_mul_left (b i) hv, Nat.mul_le_mul_right (V.prod c) bi,
        Nat.mul_le_mul_left (a i) hc]

end HakimiCircuits
