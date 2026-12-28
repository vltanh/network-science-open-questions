module

public import TreePrimes.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreePrimes


private lemma half (a k q : ℕ) (hq : 0 < q) (hb : 2*(k*q) ≤ 2*a+q) :
    k + a/q ≤ (2*a)/q := by
  apply (Nat.le_div_iff_mul_le hq).mpr
  have h₀ := Nat.div_mul_le_self a q
  by_cases h : k*q ≤ a
  · rw [add_mul]
    omega
  · have h₁ := (Nat.div_lt_iff_lt_mul hq).mpr (not_le.mp h)
    have h₂ := Nat.mul_le_mul_right q (show a/q+1 ≤ k from h₁)
    rw [add_mul, one_mul] at h₂
    rw [add_mul]
    omega

/-- Each prime power contributes the prescribed floor bound. See `lem:quotient`. -/
theorem quotient (n j q : ℕ) (hn : 0 < n) (hj : j ≤ n/2) (hq : 5 ≤ q) :
    level n q + (2*n-j-1)/q + (n-2*j)/q + j/q ≤ (2*(2*n-j-1))/q := by
  let m := n-2*j
  let a := 2*n-j-1
  have hm : m+2*j = n := by unfold m; omega
  have ha : a+1 = n+m+j := by unfold a; omega
  have hjq := Nat.div_add_mod j q
  have hmq := Nat.div_add_mod m q
  have hnq := Nat.div_add_mod n q
  have h₁ : n = q*(m/q+2*(j/q)) + (m%q+2*(j%q)) := by
    rw [mul_add, mul_left_comm q 2]
    omega
  have h₂ : n%q ≤ m%q+2*(j%q) := by
    conv_lhs => rw [h₁, Nat.mul_add_mod]
    exact Nat.mod_le _ _
  have hc : 2*((level n q + m/q+j/q)*q) ≤ 2*a+q := by
    unfold level
    rw [mul_comm _ q, mul_add q, mul_add q, mul_add q]
    split <;> simp only [mul_one, mul_zero] <;> omega
  have h := half a _ q (by omega) hc
  change level n q + a/q + m/q + j/q ≤ (2*a)/q
  omega

/-- The excess over the odd factorial occurs on one interval of residues. See `lem:interval`. -/
theorem interval (n q : ℕ) (hq : 5 ≤ q) :
    level n q = (2*n)/q - n/q +
      if q+2 ≤ 3*(n%q) ∧ 2*(n%q) < q then 1 else 0 := by
  have hr := Nat.div_add_mod n q
  have hm := Nat.mod_lt n (show 0 < q by omega)
  by_cases h : 2*(n%q) < q
  · have h₁ : (2*n)/q = 2*(n/q) := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_assoc, mul_comm (n/q)]
        omega
      · nlinarith
    rw [h₁, level]
    simp [h, show 2*(n/q) - n/q = n/q by omega]
  · have h₁ : (2*n)/q = 2*(n/q)+1 := by
      apply Nat.div_eq_of_lt_le <;> nlinarith
    have h₂ : q+2 ≤ 3*(n%q) := by omega
    simp [h₁, level, h₂, h]
    omega

/-- The residue interval corresponds to a disjoint interval of prime powers. See `lem:window`. -/
theorem window (n q k : ℕ) (hq : 5 ≤ q) :
    ((2*k+1)*q > 2*n ∧ (3*k+1)*q + 2 ≤ 3*n) ↔
    k = n/q ∧ q+2 ≤ 3*(n%q) ∧ 2*(n%q) < q := by
  have hr := Nat.div_add_mod n q
  have _ := hq
  constructor
  · rintro ⟨hu,hl⟩
    have he : n/q = k := by
      apply Nat.div_eq_of_lt_le <;> nlinarith
    rw [he] at hr ⊢
    exact ⟨rfl, by nlinarith, by nlinarith⟩
  · rintro ⟨rfl,hu,hl⟩
    constructor <;> nlinarith

end TreePrimes
