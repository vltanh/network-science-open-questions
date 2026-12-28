module

public import FlipComparison.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FlipComparison

/-- Weighted contrast for a partition into colors, `lem:colors`. -/
theorem colors {I : Type} [Fintype I] (p z : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, p i ≤ 3/8) (hs : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * (z i - z j)^2) ≤
      (16/5 : ℝ) * ∑ i, p i * (1-p i) * z i ^ 2 := by
  have row (i : I) : (∑ j, p i * p j * (z i - z j)^2) =
      p i * z i ^ 2 - 2 * (p i * z i) * (∑ j, p j * z j) +
        p i * ∑ j, p j * z j ^ 2 := by
    conv_rhs =>
      lhs
      lhs
      rw [← mul_one (p i * z i ^ 2), ← hs]
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [row]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_mul, hs, one_mul]
  have hi (i : I) : 2 * (p i * z i ^ 2) ≤
      16/5 * (p i * (1-p i) * z i ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right (hb i) (mul_nonneg (hp i) (sq_nonneg (z i)))]
  have hh := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← mul_sum, ← mul_sum] at hh
  nlinarith [sq_nonneg (∑ j, p j * z j)]

/-- Binary increments with residuals, `lem:increments`. -/
theorem increments {X I : Type} [Fintype X] [Fintype I] (p : X → ℝ)
    (b r : X → I → ℝ) (V : ℝ) (hp : ∀ x, 0 ≤ p x)
    (h : (∑ x, p x * combined (b x)^2) ≤ 8/5 * ∑ x, p x * sumSquares (b x))
    (hr : ∀ x, combined (r x) ^ 2 ≤ 3 * sumSquares (r x))
    (hb : ∑ x, p x * sumSquares (b x) ≤ V) (he : ∑ x, p x * sumSquares (r x) ≤ V/300) :
    (∑ x, p x * (combined (b x) + combined (r x))^2) ≤ 19/10 * V := by
  have hi (x : X) :
      p x * (combined (b x) + combined (r x))^2 ≤
        (11/10) * (p x * combined (b x)^2) + 33 * (p x * sumSquares (r x)) := by
    have h₀ : (combined (b x) + combined (r x))^2 ≤
        (11/10) * combined (b x)^2 + 33 * sumSquares (r x) := by
      nlinarith [sq_nonneg (combined (b x) - 10 * combined (r x)), hr x]
    nlinarith [mul_le_mul_of_nonneg_left h₀ (hp x)]
  have hh := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  have hv : 0 ≤ V := le_trans (sum_nonneg fun x _ => mul_nonneg (hp x)
    (sum_nonneg fun i _ => sq_nonneg _)) hb
  linarith

/-- Local restriction to atypical configurations, `lem:restrict`. -/
theorem restrictCell {I : Type} [Fintype I] (b : I → Prop)
    (x y z : I → ℝ) (V : ℝ)
    (hx : selected b x ≤ selected b (fun i => y i + z i))
    (hz : selected b z ≤ V/24) :
    selected b x ≤ 2 * selected b y + V/12 := by
  have hi (i : I) : (if b i then (y i + z i)^2 else 0) ≤
        2 * (if b i then y i ^ 2 else 0) + 2 * (if b i then z i ^ 2 else 0) := by
    split <;> nlinarith [sq_nonneg (y i - z i)]
  have hh := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  unfold selected at *
  linarith

/-- Absorption in a triple cell, `lem:absorb`. -/
theorem absorb {I : Type} [Fintype I] (b : I → Prop) (x y z : I → ℝ)
    (G V : ℝ) (h : V ≤ sumSquares x) (hg : 0 ≤ G)
    (hx : selected b x ≤ selected b (fun i => y i + z i))
    (hz : selected b z ≤ V/24)
    (hy : selected b y ≤ 2*G) (hc : sumSquares x - selected b x ≤ G) :
    sumSquares x ≤ 6 * G := by
  have h₀ := restrictCell b x y z V hx hz
  linarith

/-- Lower bound after squaring the generator, `lem:boost`. -/
theorem boost {I : Type} [Fintype I] (p : I → ℝ) (H D R L c : ℝ)
    (hh : 0 < H) (hd : R ≤ D) (hr : c*H ≤ R) (hl : R ≤ L)
    (h : H^2 = H + D + ∑ i, p i) (a : ℝ) (hp : a * H ≤ ∑ i, p i)
    (hc : 0 ≤ c) :
    1 + c + a ≤ H ∧ c * (1 + c + a) ≤ L := by
  have hm : 1 + c + a ≤ H := by
    apply le_of_mul_le_mul_right _ hh
    linarith
  exact ⟨hm, (mul_le_mul_of_nonneg_left hm hc).trans (hr.trans hl)⟩

end FlipComparison
