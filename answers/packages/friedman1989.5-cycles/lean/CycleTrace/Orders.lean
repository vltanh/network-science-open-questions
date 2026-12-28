module

public import CycleTrace.Samples

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CycleTrace

/-- The two errors absorb a monomial at or below the balancing exponent. See `lem:absorb`. -/
theorem absorb (r q i n k : ℕ) (b s : ℝ) (hr : 0 < r) (hi : i ≤ r)
    (hb : 0 ≤ b) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (h : b^(2*r) ≤ (q : ℝ)^(r+i)) :
    b^k * (n : ℝ)^(r-i) ≤ (q : ℝ)^k + (n : ℝ)^r * s^k := by
  have hne : 2*r ≠ 0 := by omega
  apply le_of_pow_le_pow_left₀ hne (by positivity)
  let X := (q:ℝ)^k
  let Y := (n:ℝ)^r * s^k
  have hx : 0 ≤ X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hs' : (s^k)^2 = X := by
    unfold X
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq]
  calc
    _ = (b^(2*r))^k * ((n:ℝ)^(r-i))^(2*r) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm k, pow_mul]
    _ ≤ ((q:ℝ)^(r+i))^k * ((n:ℝ)^(r-i))^(2*r) := by gcongr
    _ = X^(r+i) * ((n:ℝ)^r)^(2*(r-i)) := by
      unfold X
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        Nat.mul_comm k, show (r-i)*(2*r) = r*(2*(r-i)) by ring]
    _ = X^(2*i) * Y^(2*(r-i)) := by
      unfold Y
      rw [mul_pow, pow_mul (s^k), hs', mul_comm (((n:ℝ)^r) ^ (2*(r-i)))]
      rw [← mul_assoc, ← pow_add, show 2*i + (r-i) = r+i by omega]
    _ ≤ (X+Y)^(2*i) * (X+Y)^(2*(r-i)) :=
      mul_le_mul (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) _)
        (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) _) (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_add, show 2*i + 2*(r-i) = 2*r by omega]

/-- The aggregate estimate is equivalent to a finite list of inequalities. See `thm:criterion`. -/
theorem criterion (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (μ : ℕ → ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (he : s^2 = (q : ℝ)) (hc : 0 ≤ C) (hT : Expansion r q T A C h)
    (hb : ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k| ≤ C * (k : ℝ)^h * (max s (μ i))^k)
    (hd : Detects r q A μ) :
    Fits r q s T ↔ Test r q μ := by
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  constructor
  · intro hF
    obtain ⟨B,H,hB,hA⟩ := sampling r q s C h T A hr hq hs he hc hT hF
    intro i hi
    refine hd i hi _ (pow_le_pow_right₀ hq1 (by omega)) ⟨B,H,hB,?_⟩
    intro j hj k hk
    exact (hA j (by omega) k hk).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hq1 (by omega)) _) (by positivity))
  · intro htest
    refine ⟨(1+r)*C,h,by positivity,?_⟩
    intro n k hN hk
    let X := (q:ℝ)^k + (n:ℝ)^r * s^k
    have ha : ∀ i ∈ range r, |A i k * (n:ℝ)^(r-i)| ≤ C * (k:ℝ)^h * X := by
      intro i hi
      have hir := mem_range.mp hi
      have hmax : max s (μ i) ^ (2*r) ≤ (q:ℝ)^(r+i) := by
        rcases le_total s (μ i) with hsm | hms
        · rw [max_eq_right hsm]
          exact htest i hir
        · rw [max_eq_left hms, pow_mul, he]
          exact pow_le_pow_right₀ hq1 (by omega)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(r-i))]
      calc
        _ ≤ C * (k:ℝ)^h * max s (μ i)^k * (n:ℝ)^(r-i) :=
          mul_le_mul_of_nonneg_right (hb i hir k hk) (by positivity)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (absorb r q i n k _ s hr hir.le (le_max_of_le_left hs.le) hs he hmax)
            (by positivity)
    let U := ∑ i ∈ range r, A i k * (n:ℝ)^(r-i)
    calc
      _ ≤ |T n k - U| + |U| := by simpa using abs_sub_le (T n k) U 0
      _ ≤ C * (k:ℝ)^h * (q:ℝ)^k + ∑ _ ∈ range r, C * (k:ℝ)^h * X :=
        add_le_add (hT n k hN hk) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ha))
      _ ≤ C * (k:ℝ)^h * X + (r:ℝ) * (C * (k:ℝ)^h * X) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        refine add_le_add ?_ le_rfl
        unfold X
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ = _ := by unfold X; ring

end CycleTrace
