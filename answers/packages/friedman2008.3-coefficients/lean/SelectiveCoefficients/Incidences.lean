module

public import SelectiveCoefficients.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SelectiveCoefficients

/-- Control the single-use incidences at a vertex by its degree. See `lem:local`. -/
theorem localIncidences (d m c : ℕ) (hm : m ≤ d) (hp : m = d → Even d)
    (hd : 3 ≤ d ∨ c = 1) (h0 : 1 ≤ d) : m + 4 ≤ 2*d + 2*c := by
  by_cases h : m = d
  · obtain ⟨j, hj⟩ := hp h
    omega
  omega

/-- Count single-use chains from the excess degree, allowing distinguished vertices. See `thm:singles`. -/
theorem singles {V : Type} (s : Finset V) (d m c : V → ℕ) (h a : ℕ)
    (h0 : ∀ v ∈ s, 1 ≤ d v) (hm : ∀ v ∈ s, m v ≤ d v)
    (hp : ∀ v ∈ s, m v = d v → Even (d v))
    (hd : ∀ v ∈ s, 3 ≤ d v ∨ c v = 1)
    (hc : ∑ v ∈ s, c v ≤ 2)
    (hg : (∑ v ∈ s, d v) + 2 = 2*h + 2*s.card)
    (ha : ∑ v ∈ s, m v = 2*a) : a ≤ 2*h := by
  have hsum := sum_le_sum (s := s)
    (fun v hv => localIncidences _ _ _ (hm v hv) (hp v hv) (hd v hv) (h0 v hv))
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum
  omega

/-- Bound a pole using the order of a witness and specialize at the first loss. See `thm:pole`. -/
theorem poleOrder (i r t τ h a m p : ℕ) (ht : τ ≤ t) (hr : t + h = r)
    (ha : a ≤ 2*h) (hm : m + 2*r ≤ 2*i) (hp : p ≤ a + m)
    (hs : 0 < p → 0 < a) :
    p + 2*τ ≤ 2*i ∧ (0 < p → τ < i) ∧
      (i = τ + 1 → 0 < p → r = i ∧ t = τ ∧ h = 1 ∧ m = 0 ∧ p ≤ 2) := by
  omega

/-- Sum the possible lengths of a tail and a bridge. See `lem:attachments`. -/
theorem attachments (q : ℝ) (hq : 1 < q) :
    bridge q = 1/(q*(q-1)) ∧ tails q = (q+1)/q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have ht := hasSum_geometric_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq)
  have hb : bridge q = 1/(q*(q-1)) := by
    unfold bridge
    simp_rw [pow_add]
    rw [tsum_mul_right, ht.tsum_eq]
    have hx : (1 - q⁻¹) = (q-1) / q := by field_simp
    rw [hx]
    field_simp
  refine ⟨hb, ?_⟩
  unfold tails
  rw [tsum_mul_left]
  change 1 + (q-1) * bridge q = _
  rw [hb]
  field_simp

/-- Combine a direct chord and a positive bridge. See `thm:port`. -/
theorem portProduct (q a b c : ℝ) (hq : 1 < q) :
    port q a b c = a*b/q^2 := by
  obtain ⟨h1,h2⟩ := attachments q hq
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  unfold port
  rw [h1, h2]
  field_simp
  ring

/-- Sum the port products and detect a positive contribution. See `thm:loss`. -/
theorem loss {I : Type} (s : Finset I) (q : ℝ) (a b c w : I → ℝ) (hq : 1 < q)
    (hw : ∀ i ∈ s, 0 ≤ w i * (a i * b i))
    (hp : ∃ i ∈ s, 0 < w i * (a i * b i)) :
    (∑ i ∈ s, w i * port q (a i) (b i) (c i)) =
      (∑ i ∈ s, w i * (a i * b i)) / q^2 ∧
    0 < ∑ i ∈ s, w i * port q (a i) (b i) (c i) := by
  have hq0 : 0 < q := by linarith
  have hh : (∑ i ∈ s, w i * port q (a i) (b i) (c i)) =
      (∑ i ∈ s, w i * (a i * b i)) / q^2 := by
    simp_rw [portProduct q _ _ _ hq, div_eq_mul_inv, sum_mul, mul_assoc]
  exact ⟨hh, hh.symm ▸ div_pos (sum_pos' hw hp) (by positivity)⟩

end SelectiveCoefficients
