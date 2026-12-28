module

public import TreePrimes.Formula

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreePrimes


lemma monov {p a b : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) : multiplicity p a ≤ multiplicity p b := by
  rw [Nat.multiplicity_eq_factorization hp.out, Nat.multiplicity_eq_factorization hp.out]
  exact (Nat.factorization_le_iff_dvd ha hb).mpr hab p

lemma factorial_split (k : ℕ) :
    (2*k).factorial = 2^k * k.factorial * odds k := by
  by_cases h : k = 0
  · subst k
    rfl
  have h₁ := Nat.factorial_eq_mul_doubleFactorial (2*k-1)
  rw [show 2*k-1+1 = 2*k by omega, Nat.doubleFactorial_two_mul] at h₁
  exact h₁

lemma odd_val (p k : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    multiplicity p (2*k).factorial = multiplicity p k.factorial + multiplicity p (odds k) := by
  have hx := odds_pos k
  have hf := Nat.factorial_pos k
  rw [factorial_split, Nat.multiplicity_mul (by positivity) (by positivity),
    Nat.multiplicity_mul (by positivity) (by positivity), Nat.multiplicity_pow,
    multiplicity_primes hp, mul_zero, zero_add]

lemma sum_lower (p : ℕ) [Fact p.Prime] (I : Finset ℕ) (F : ℕ → ℚ) (b : ℤ)
    (hf : ∀ i ∈ I, b ≤ padicValRat p (F i)) (hne : ∑ i ∈ I, F i ≠ 0) :
    b ≤ padicValRat p (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => exact False.elim (hne (sum_empty))
  | @insert i I hi ih =>
    rw [sum_insert hi] at hne ⊢
    have ht := hf i (by simp)
    by_cases h : ∑ j ∈ I, F j = 0
    · rw [h, add_zero]
      exact ht
    have hu := ih (fun j hj => hf j (by simp [hj])) h
    by_cases hz : F i = 0
    · rw [hz, zero_add]
      exact hu
    exact (le_min ht hu).trans (padicValRat.min_le_padicValRat_add hne)

lemma minimum_val (p n i : ℕ) [Fact p.Prime] (hi : i ≤ n/2)
    (hm : ∀ j ≤ n/2, j ≠ i → padicValRat p (term n i) < padicValRat p (term n j)) :
    coeff n ≠ 0 ∧ padicValRat p (coeff n) = padicValRat p (term n i) := by
  let I := (range (n/2+1)).erase i
  let s := ∑ j ∈ I, term n j
  have he : coeff n = term n i + s := (add_sum_erase _ _ (mem_range.mpr (by omega))).symm
  rw [he]
  by_cases hs : s = 0
  · rw [hs, add_zero]
    exact ⟨term_ne n i,rfl⟩
  have hv : padicValRat p (term n i)+1 ≤ padicValRat p s := by
    apply sum_lower p I (term n) _ _ hs
    intro j hj
    have hh := mem_erase.mp hj
    exact hm j (Nat.le_of_lt_succ (mem_range.mp hh.2)) hh.1
  have hne : term n i + s ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, padicValRat.neg] at hv
    omega
  exact ⟨hne, padicValRat.add_eq_of_lt hne (term_ne n i) hs hv⟩

lemma term_val (p n j : ℕ) [Fact p.Prime] :
    padicValRat p (term n j) =
    (j:ℤ)*(multiplicity p 2 - (multiplicity p 3:ℤ)) + multiplicity p (odds (2*n-j-1)) -
      ((n:ℤ)*multiplicity p 2 + multiplicity p (n-2*j).factorial + multiplicity p j.factorial) := by
  have ho := odds_pos (2*n-j-1)
  have hf := Nat.factorial_pos (n-2*j)
  have hg := Nat.factorial_pos j
  have hpow : (-2/3:ℚ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [term, padicValRat.div (mul_ne_zero hpow (by positivity)) (by positivity),
    padicValRat.mul hpow (by positivity), padicValRat.pow, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.neg, padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity), padicValRat.pow]
  norm_cast

private lemma v2_odd (k : ℕ) : multiplicity 2 (odds k) = 0 := by
  have h := multiplicity_factorial_mul (p := 2) k
  have ho := odds_pos k
  have hf := Nat.factorial_pos k
  rw [factorial_split, Nat.multiplicity_mul (by positivity) (by positivity),
    Nat.multiplicity_mul (by positivity) (by positivity), Nat.multiplicity_pow,
    Nat.Prime.multiplicity_self] at h
  omega

/-- The first summand alone determines the exact valuation at two. See `thm:two`. -/
theorem two (n : ℕ) :
    coeff n ≠ 0 ∧ padicValRat 2 (coeff n) =
      -((n + multiplicity 2 n.factorial : ℕ) : ℤ) := by
  have hv (j : ℕ) : padicValRat 2 (term n j) =
      (j:ℤ)-((n:ℤ)+multiplicity 2 (n-2*j).factorial + multiplicity 2 j.factorial) := by
    rw [term_val, Nat.Prime.multiplicity_self, multiplicity_primes (show 2 ≠ 3 by decide), v2_odd]
    simp
  have h0 : padicValRat 2 (term n 0) =
      -((n + multiplicity 2 n.factorial : ℕ):ℤ) := by simp [hv]
  rw [← h0]
  apply minimum_val 2 n 0 (by omega)
  intro j hj hne
  have h₁ := Nat.factorial_mul_factorial_dvd_factorial (show j ≤ n by omega)
  have h₂ := Nat.factorial_dvd_factorial (show n-2*j ≤ n-j by omega)
  have h₃ := monov (p:=2) (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero n) ((mul_dvd_mul_left j.factorial h₂).trans h₁)
  rw [Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h₃
  rw [h0,hv]
  omega

end TreePrimes
