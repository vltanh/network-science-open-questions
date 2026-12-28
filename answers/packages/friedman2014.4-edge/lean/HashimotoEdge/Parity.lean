module

public import HashimotoEdge.Series

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace HashimotoEdge

/-- Combine the positive and negative real poles on each parity. See `lem:parity`. -/
theorem parity (s a b : ℂ) (h m : ℕ) :
    term a s h (2*m) + term b (-s) h (2*m) =
      (a+b) * (((2*m+h).choose h):ℂ) * (s^2)^m ∧
    term a s h (2*m+1) + term b (-s) h (2*m+1) =
      s*(a-b) * (((2*m+1+h).choose h):ℂ) * (s^2)^m := by
  unfold term
  constructor
  · rw [pow_mul, pow_mul, neg_sq]
    ring
  · rw [pow_succ, pow_succ (-s), pow_mul, pow_mul, neg_sq]
    ring

/-- Coefficient extraction from the even variable. See `lem:paired`. -/
theorem pairedSeries (q z : ℂ) (h : ℕ) (hz : ‖q*z^2‖ < 1) :
    HasSum (fun m : ℕ => ((m+h).choose h:ℂ) * q^m * z^(2*m)) (1/(1-q*z^2)^(h+1)) ∧
    HasSum (fun m : ℕ => ((m+h).choose h:ℂ) * q^m * z^(2*m+1)) (z/(1-q*z^2)^(h+1)) := by
  have hsum := hasSum_choose_mul_geometric_of_norm_lt_one h hz
  have he : HasSum (fun m : ℕ => ((m+h).choose h:ℂ) * q^m * z^(2*m))
      (1/(1-q*z^2)^(h+1)) := by
    refine hsum.congr_fun fun m => ?_
    rw [mul_pow, pow_mul]
    ring
  refine ⟨he, ?_⟩
  have ho := he.mul_left z
  rw [mul_one_div] at ho
  refine ho.congr_fun fun m => ?_
  rw [pow_succ]
  ring

/-- The odd first-lap contribution of a reciprocal pair vanishes. See `lem:cancel`. -/
theorem cancellation (q x : ℂ) (hq : q ≠ 0) (hx : x ≠ 0) (hne : q ≠ x^2) :
    oddFactor q x + oddFactor q (q/x) = 0 := by
  have hn : q - x^2 ≠ 0 := sub_ne_zero.mpr hne
  have h : q - (q/x)^2 = -q*(q-x^2)/x^2 := by field_simp; ring
  unfold oddFactor
  rw [h]
  field_simp
  ring

/-- Odd first laps in a Bass factorization. See `lem:first`. -/
theorem firstLap (q : ℂ) (m h : ℕ) (I : Finset ℕ) (x : ℕ → ℂ)
    (hq : q ≠ 0) (_h₁ : q ≠ 1) (hx : ∀ i ∈ I, x i ≠ 0 ∧ q ≠ (x i)^2) :
    (∑ i ∈ I, (oddFactor q (x i) + oddFactor q (q/x i))) +
        m * oddFactor q 1 + (m+h:ℕ) * oddFactor q (-1) = -(h:ℂ)*q/(q-1) := by
  have hzero : ∑ i ∈ I, (oddFactor q (x i) + oddFactor q (q/x i)) = 0 :=
    sum_eq_zero fun i hi => cancellation _ _ hq (hx i hi).1 (hx i hi).2
  rw [hzero]
  simp only [oddFactor, one_pow, neg_sq, Nat.cast_add]
  ring

private theorem oddMajorant (q B : ℝ) (t : ℕ → ℝ) (hq : 1 < q) (hB : 0 ≤ B)
    (ht : ∀ k : ℕ, 0 ≤ t k ∧ t k ≤ B*q^k) (k : ℕ) :
    0 ≤ oddTail q t k ∧ oddTail q t k ≤ B * (q/(q-1)) * (1/q)^k := by
  have hq' : 0 < q := by linarith
  have h : q ≤ q^(2*k+1) := by
    apply le_self_pow₀ hq.le
    omega
  have hp : 0 < q^(2*k+1)-1 := by linarith
  obtain ⟨h₀,h₁⟩ := ht (2*k+1)
  unfold oddTail
  refine ⟨div_nonneg h₀ (by positivity), ?_⟩
  apply le_trans (div_le_div_of_nonneg_right h₁ (by positivity))
  rw [one_div, inv_pow]
  have hm : 0 < q-1 := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hB]

/-- Absolute convergence and explicit truncation error of the odd trace sum. See `lem:odd`. -/
theorem oddSum (q B : ℝ) (t : ℕ → ℝ) (N : ℕ) (hq : 1 < q) (hB : 0 ≤ B)
    (ht : ∀ k : ℕ, 0 ≤ t k ∧ t k ≤ B*q^k) :
    Summable (oddTail q t) ∧
    (∑' j, oddTail q t (j+N)) ≤ B*(q/(q-1))^2*(1/q)^N := by
  have hq' : 0 < q := by linarith
  have hk := oddMajorant q B t hq hB ht
  have hgeo := hasSum_geometric_of_lt_one (by positivity : 0 ≤ 1/q)
    ((div_lt_one hq').mpr hq)
  have hsum := Summable.of_nonneg_of_le (fun n => (hk n).1) (fun n => (hk n).2)
    (hgeo.mul_left (B*(q/(q-1)))).summable
  refine ⟨hsum, ?_⟩
  have hs := (summable_nat_add_iff N).mpr hsum
  have hu := hgeo.mul_left (B*(q/(q-1))*(1/q)^N)
  calc
    _ ≤ ∑' j : ℕ, (B*(q/(q-1))*(1/q)^N)*(1/q)^j := by
      refine hs.tsum_le_tsum (fun j => ?_) hu.summable
      apply (hk (j+N)).2.trans
      rw [pow_add]
      exact le_of_eq (by ring)
    _ = _ := by
      rw [hu.tsum_eq, show 1-1/q = (q-1)/q by field_simp]
      rw [inv_div]
      ring

/-- Combine the odd loop term with the fixed terminal term. See `lem:combine`. -/
theorem boundary (A q h b C T : ℝ) (i : ℕ) (H : ℝ)
    (hmark : H = 2*(3*(i:ℝ)-1)*C) :
    A^i*H*(-h*q/(q-1)+T) + A^i*H*b*h*q/(q-1) =
      A^i*(2*(3*(i:ℝ)-1)*C)*((b-1)*h*q/(q-1)+T) := by
  rw [hmark]
  ring

end HashimotoEdge
