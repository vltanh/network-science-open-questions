module

public import ScoreLift.Padding
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace ScoreLift

private lemma centralLower (x : ℕ) : 2^x ≤ x.centralBinom := by
  induction x with
  | zero => simp
  | succ x ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos x)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left x ih, Nat.zero_le (x * x.centralBinom)]

private lemma manyFactors (L : ℕ) (pos : 0 < L) :
    L ≤ #((16 * L^2).centralBinom.primeFactors) := by
  let x := 16 * L^2
  let S := x.centralBinom.primeFactors
  have xpos : 0 < x := by unfold x; positivity
  have bound : 2*x ≤ 2^(16*L) := by
    calc
      2*x = 2^5 * L^2 := by unfold x; ring
      _ ≤ 2^5 * (2^L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(5 + L*2) := by rw [pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have cmp : 2^x ≤ 2^((16*L) * #S) := by
    calc
      2^x ≤ x.centralBinom := centralLower x
      _ = ∏ p ∈ S, p ^ x.centralBinom.factorization p :=
        Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero x)
      _ ≤ ∏ _p ∈ S, 2*x := by
        apply prod_le_prod
        intro p _
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.pow_factorization_choose_le (by omega)
      _ ≤ (2^(16*L))^#S := by rw [prod_const]; exact Nat.pow_le_pow_left bound _
      _ = _ := (pow_mul ..).symm
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 16 * L)
  simpa only [S, x, sq, mul_assoc] using h

/-- A quadratic upper bound on the primes needed for reconstruction. See `thm:supply`. -/
theorem supply (A t : ℕ) :
    t < #((Ioc A (32 * (A + t + 2)^2)).filter Nat.Prime) := by
  let x := 16 * (A + t + 2)^2
  let S := x.centralBinom.primeFactors
  let P := (Ioc A (32 * (A + t + 2)^2)).filter Nat.Prime
  have cover : S ⊆ range (A+1) ∪ P := by
    intro p hp
    refine mem_union.mpr ?_
    by_cases low : p ≤ A
    · exact Or.inl (mem_range.mpr (by omega))
    have upper : p ≤ 2*x := by
      by_contra! huge
      have ne : x.centralBinom.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      apply ne
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.factorization_choose_eq_zero_of_lt huge
    exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by unfold x at upper; omega⟩,
      Nat.prime_of_mem_primeFactors hp⟩)
  have h := (manyFactors (A+t+2) (by omega)).trans
    ((card_le_card cover).trans (card_union_le _ _))
  rw [card_range] at h
  change t < #P
  omega

/-- All queries lie in the promised set and their answers determine the table count.
See `thm:reconstruct`. -/
theorem reconstruct {m n k : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hr : ∀ i, r i ≤ n) (hc : ∀ j, c j ≤ m) (total : ∑ i, r i = ∑ j, c j) (hk : 3 ≤ k) :
    let A := m + n + 2
    let P := (Ioc A (32 * (A + m*n + 2)^2)).filter Nat.Prime
    let ask := fun p : ℕ =>
      let b := (p ^ k - n) / 2
      let z := p ^ k - n - b
      query p (fun i => r i + b)
        (Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0))
    (∀ p ∈ P, Nonempty (Fiber (ask p)) ∧
      ∀ v, 2 * ask p v + 1 ≤ m + p^(k+1) + 4*p^2 ∧
        m + p^(k+1) ≤ 2 * ask p v + 1 + 4*p^2) ∧
    ∀ y : ℕ, y ≤ 2^(m*n) →
      (∀ p ∈ P, Nat.card (Fiber (ask p)) ≡ 2^half (p^(k+1)) * y [MOD p]) →
      y = Nat.card (Tables r c) := by
  intro A P ask
  have valid : ∀ p ∈ P, Nat.Prime p ∧ 2 < p := by
    intro p hp
    obtain ⟨h, pr⟩ := mem_filter.mp hp
    have := (mem_Ioc.mp h).1
    exact ⟨pr, by unfold A at this; omega⟩
  have big : 2^(m*n) < ∏ p ∈ P, p := by
    calc
      _ < 2^#P := Nat.pow_lt_pow_right (by decide) (supply A (m*n))
      _ = ∏ _ ∈ P, 2 := (prod_const _).symm
      _ ≤ _ := prod_le_prod fun p hp => (valid p hp).2.le
  have data (p : ℕ) (h : p ∈ P) :=
    let hp := (mem_Ioc.mp (mem_filter.mp h).1).1
    let prime := (valid p h).1
    paddedQuery r c hr hc total prime (prime.odd_of_ne_two (valid p h).2.ne')
      (by unfold A at hp; omega) (by unfold A at hp; omega) hk
  constructor
  · intro p h
    exact ⟨(data p h).2.1, (data p h).2.2.1⟩
  · intro y small res
    apply recover r c P valid big (fun p => half (p^(k+1))) y small
    intro p h
    exact (res p h).symm.trans (data p h).2.2.2

end ScoreLift
