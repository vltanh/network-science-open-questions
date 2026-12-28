module

public import TreePrimes.Answer

public section
open Finset
open TreePrimes
open scoped Classical

namespace TreePrimesChallenge

theorem expansion (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ range (n/2+1), integrated n j = coeff n := by
  exact TreePrimes.expansion n hn

theorem adjacent (n j : ℕ) (hj : j < n/2) :
    term n (j+1) = term n j * ratio n j := by
  exact TreePrimes.adjacent n j hj

theorem formula (n : ℕ) :
    coeff n = (odds (2*n-1):ℚ) / (2^n * (n.factorial:ℚ)) * gauss n := by
  exact TreePrimes.formula n

theorem two (n : ℕ) :
    coeff n ≠ 0 ∧ padicValRat 2 (coeff n) =
      -((n + multiplicity 2 n.factorial : ℕ) : ℤ) := by
  exact TreePrimes.two n

theorem tripling (k : ℕ) :
    multiplicity 3 (odds (3*k)) = k + multiplicity 3 (odds k) := by
  exact TreePrimes.tripling k

theorem three (n : ℕ) (hn : 0 < n) :
    padicValRat 3 (coeff n) = multiplicity 3 ((2*(n/2)).choose (n/2)) := by
  exact TreePrimes.three n hn

theorem quotient (n j q : ℕ) (hn : 0 < n) (hj : j ≤ n/2) (hq : 5 ≤ q) :
    level n q + (2*n-j-1)/q + (n-2*j)/q + j/q ≤ (2*(2*n-j-1))/q := by
  exact TreePrimes.quotient n j q hn hj hq

theorem valuation (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (h : 5 ≤ p) :
    (bound n p:ℤ) ≤ padicValRat p (coeff n) := by
  exact TreePrimes.valuation n p hn hp h

theorem denominator (n : ℕ) (hn : 0 < n) :
    (coeff n).den = 2^(n + multiplicity 2 n.factorial) := by
  exact TreePrimes.denominator n hn

theorem coverage (n p : ℕ) (hp : p.Prime) (h : 5 ≤ p) (hpn : p+2 ≤ 3*n) :
    (p:ℤ) ∣ (coeff n).num := by
  exact TreePrimes.coverage n p hp h hpn

theorem interval (n q : ℕ) (hq : 5 ≤ q) :
    level n q = (2*n)/q - n/q +
      if q+2 ≤ 3*(n%q) ∧ 2*(n%q) < q then 1 else 0 := by
  exact TreePrimes.interval n q hq

theorem window (n q k : ℕ) (hq : 5 ≤ q) :
    ((2*k+1)*q > 2*n ∧ (3*k+1)*q + 2 ≤ 3*n) ↔
    k = n/q ∧ q+2 ≤ 3*(n%q) ∧ 2*(n%q) < q := by
  exact TreePrimes.window n q k hq

theorem sharp (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (h : 5 ≤ p) :
    ∃ j ≤ n/2, padicValRat p (term n j) = (bound n p:ℤ) ∧
      ∀ k ≤ n/2, padicValRat p (term n j) ≤ padicValRat p (term n k) := by
  exact TreePrimes.sharp n p hn hp h

end TreePrimesChallenge
