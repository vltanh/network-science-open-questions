module

public import LateClique.Product

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type}

/-- Convert weighted forward and reverse switching counts into growth of a layer. See `lem:switch`. -/
theorem switchBound {I J : Type} (A : Finset I) (B : Finset J)
    (p : I → ℝ) (q : J → ℝ) (s : I → J → ℝ) (L R : ℝ)
    (hl : 0 < L) (hr : 2*R ≤ L) (hq : ∀ j ∈ B, 0 ≤ q j)
    (hf : ∀ i ∈ A, L * p i ≤ ∑ j ∈ B, s i j)
    (hb : ∀ j ∈ B, ∑ i ∈ A, s i j ≤ R * q j) :
    2 * ∑ i ∈ A, p i ≤ ∑ j ∈ B, q j := by
  have ht : L * ∑ i ∈ A, p i ≤ R * ∑ j ∈ B, q j := by
    rw [mul_sum, mul_sum]
    exact (sum_le_sum hf).trans (by rw [sum_comm]; exact sum_le_sum hb)
  apply le_of_mul_le_mul_left _ hl
  linarith [mul_le_mul_of_nonneg_right hr (sum_nonneg hq)]

/-- Evaluate a convergent tail recurrence by its integrating factor. See `lem:tail`. -/
theorem tailLimit (p b d g h : ℕ → ℝ) (c : ℝ)
    (hb : ∀ j, 0 < b j) (hp : p 0 = 1) (h0 : g 0 = 1)
    (hd : ∀ j, d j * p (j+1) = b j * p j + h j)
    (hg : ∀ j, g (j+1) * b j = g j * d j)
    (hc : Filter.Tendsto (fun j : ℕ => (j:ℝ)^4 / g j) Filter.atTop (nhds c))
    (hs : Summable (fun j => g j * h j / b j))
    (hn : ∀ j, 0 < g j) :
    Filter.Tendsto (fun j : ℕ => (j:ℝ)^4 * p j) Filter.atTop
      (nhds (c * (1 + ∑' j, g j * h j / b j))) := by
  have he (n : ℕ) : g n * p n = 1 + ∑ j ∈ range n, g j * h j / b j := by
    induction n with
    | zero => simp [hp, h0]
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc, ← ih]
      have hbn := hb n
      field_simp
      linarith [congrArg (fun z => z * p (n+1)) (hg n),
        congrArg (fun z => z * g n) (hd n)]
  have ht : Filter.Tendsto (fun j => g j * p j) Filter.atTop
      (nhds (1 + ∑' j, g j * h j / b j)) := by
    simp_rw [he]
    exact hs.hasSum.tendsto_sum_nat.const_add 1
  convert hc.mul ht using 1
  funext j
  have hj := hn j
  change (j:ℝ)^4 * p j = (j:ℝ)^4 / g j * (g j * p j)
  field_simp

end LateClique
