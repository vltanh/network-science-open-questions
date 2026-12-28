module

public import TreePrimes.Three
public import TreePrimes.Digits

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreePrimes


private lemma bound_term (n p j : ℕ) (hn : 0 < n) (hp : p.Prime) (h : 5 ≤ p) (hj : j ≤ n/2) :
    (bound n p:ℤ) ≤ padicValRat p (term n j) ∧
    ((∀ i ∈ Ico 1 (Nat.log p (4*n)+1), tight n (n-2*j) j (p^i)) →
      padicValRat p (term n j) = (bound n p:ℤ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp₂ : p ≠ 2 := by omega
  have hp₃ : p ≠ 3 := by omega
  rw [term_val, multiplicity_primes hp₂, multiplicity_primes hp₃]
  simp only [Nat.cast_zero, sub_zero, mul_zero, zero_add]
  let a := 2*n-j-1
  have ha : a ≤ 2*n := by unfold a; omega
  have h₁ (m : ℕ) (hm : m ≤ 4*n) :
      multiplicity p m.factorial = ∑ i ∈ Ico 1 (Nat.log p (4*n)+1), m / p^i :=
    multiplicity_factorial (Nat.lt_succ_of_le (Nat.log_mono_right hm))
  have hs (i : ℕ) (hi : i ∈ Ico 1 (Nat.log p (4*n)+1)) : 5 ≤ p^i :=
    h.trans (Nat.le_self_pow (by have := mem_Ico.mp hi; omega) p)
  have hw := odd_val p a hp₂
  have he : bound n p + multiplicity p a.factorial + multiplicity p (n-2*j).factorial +
      multiplicity p j.factorial =
      ∑ i ∈ Ico 1 (Nat.log p (4*n)+1), (level n (p^i) + a/p^i + (n-2*j)/p^i + j/p^i) := by
    rw [h₁ a (by omega), h₁ (n-2*j) (by omega), h₁ j (by omega),
      bound, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  rw [h₁ (2*a) (by omega)] at hw
  constructor
  · have h₂ := he.le.trans ((sum_le_sum fun i hi => quotient n j (p^i) hn hj (hs i hi)).trans hw.le)
    unfold a at h₂
    omega
  · intro ht
    have h₂ := he.trans ((sum_congr rfl fun i hi => tight_eval n j (p^i) hn hj (hs i hi)
      (ht i hi)).trans hw)
    unfold a at h₂
    omega

/-- All odd primes greater than three have a uniform lower bound. See `thm:valuation`. -/
theorem valuation (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (h : 5 ≤ p) :
    (bound n p:ℤ) ≤ padicValRat p (coeff n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply sum_lower p _ _ _ _ (two n).1
  intro j hj
  exact (bound_term n p j hn hp h (Nat.le_of_lt_succ (mem_range.mp hj))).1

/-- The denominator in lowest terms is exactly a power of two. See `cor:denominator`. -/
theorem denominator (n : ℕ) (hn : 0 < n) :
    (coeff n).den = 2^(n + multiplicity 2 n.factorial) := by
  refine Nat.eq_of_factorization_eq (Rat.den_ne_zero _) (by positivity) ?_
  intro p
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    rw [← Nat.multiplicity_eq_factorization hp, ← Nat.multiplicity_eq_factorization hp,
      Nat.multiplicity_pow]
    have hm := Rat.num_or_den_zero_padicVal (coeff n) hp
    by_cases h : p = 2
    · subst p
      rw [Nat.Prime.multiplicity_self, mul_one]
      have he := (two n).2
      rw [padicValRat_def] at he
      omega
    · rw [multiplicity_primes h, mul_zero]
      have he : 0 ≤ padicValRat p (coeff n) := by
        by_cases h₃ : p = 3
        · subst p
          rw [three n hn]
          positivity
        · have hh := hp.eq_two_or_odd
          have hp₀ := hp.two_le
          exact le_trans (by positivity) (valuation n p hn hp (by omega))
      rw [padicValRat_def] at he
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Each prime from five through three times the index minus two divides the numerator. See `cor:coverage`. -/
theorem coverage (n p : ℕ) (hp : p.Prime) (h : 5 ≤ p) (hpn : p+2 ≤ 3*n) :
    (p:ℤ) ∣ (coeff n).num := by
  have h₁ : 0 < level n (p^1) := by
    rw [pow_one, level]
    by_cases hnp : p ≤ n
    · have hv : 1 ≤ n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
      omega
    · rw [Nat.mod_eq_of_lt (by omega), ite_eq_left hpn]
      exact Nat.succ_pos _
  have h₂ : level n (p^1) ≤ bound n p := by
    have hl := Nat.log_pos hp.one_lt (show p ≤ 4*n by omega)
    exact single_le_sum (f:=fun i => level n (p^i)) (fun _ _ => Nat.zero_le _)
      (mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have h₃ := valuation n p (by omega) hp h
  rw [padicValRat.multiplicity_sub_multiplicity] at h₃
  apply dvd_of_multiplicity_pos
  omega

/-- A single summand attains all the required minima for a fixed prime. See `thm:sharp`. -/
theorem sharp (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (h : 5 ≤ p) :
    ∃ j ≤ n/2, padicValRat p (term n j) = (bound n p:ℤ) ∧
      ∀ k ≤ n/2, padicValRat p (term n j) ≤ padicValRat p (term n k) := by
  obtain ⟨j,hj,he⟩ := digits n p hp h
  have hv := (bound_term n p j hn hp h hj).2 he
  refine ⟨j,hj,hv,?_⟩
  intro k hk
  rw [hv]
  exact (bound_term n p k hn hp h hk).1

end TreePrimes
