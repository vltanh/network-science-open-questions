module

public import MayerRatios.CompactMomentGrowth

@[expose] public section

namespace MayerRatios.Slit.Compact

open Finset Polynomial Threshold.Spectral
open scoped Classical
noncomputable section

variable {u : ℕ → ℝ} {R : ℝ}

/-- Map the interval of radius R onto the unit interval. -/
def coordinate (R : ℝ) : ℝ[X] := C ((2*R)⁻¹) * (X + C R)

lemma inverse_coordinate (hr : 0 < R) :
    C (2*R) * coordinate R + C (-R) = X := by
  rw [coordinate,← mul_assoc,← map_mul,mul_inv_cancel₀ (by positivity),map_one,one_mul,map_neg]
  ring

lemma complement (hr : 0 < R) :
    1-coordinate R = C ((2*R)⁻¹) * (C R - X) := by
  have h : C ((2*R)⁻¹) * (2 * C R) = 1 := by
    rw [← map_ofNat C 2,← map_mul,← map_mul,inv_mul_cancel₀ (by positivity),map_one]
  unfold coordinate
  linear_combination -h

/-- At even degree the two exponents have the same parity. -/
lemma even_positive {c : ℝ} (hr : 0 < R) (hb : ∀ n, |u n| ≤ c * R^n)
    (hp : ∀ k (a : Fin k → ℝ), 0 ≤ hankel u k a) (i j : ℕ) (h : i % 2 = j % 2) :
    0 ≤ functional u (coordinate R ^ i * (1-coordinate R)^j) := by
  let q := coordinate R ^ (i/2) * (1-coordinate R) ^ (j/2)
  have hq : q^2 = coordinate R ^ (i/2*2) * (1-coordinate R) ^ (j/2*2) := by
    unfold q
    rw [mul_pow,← pow_mul,← pow_mul]
  rcases Nat.mod_two_eq_zero_or_one i with he|he
  · have hv := positive hp q
    rw [hq,show i/2*2 = i by omega,show j/2*2 = j by omega] at hv
    exact hv
  have heq : coordinate R ^ i * (1-coordinate R)^j =
      (C R^2 - X^2) * (C ((2*R)⁻¹)*q)^2 := by
    conv_lhs => rw [show i = i/2*2+1 by omega,show j = j/2*2+1 by omega,pow_succ,pow_succ]
    rw [mul_pow,hq,complement hr]
    unfold coordinate
    ring
  rw [heq]
  exact localize hr hb hp _

/-- Bernstein weights, with an auxiliary polynomial multiplier. -/
def massAt (u : ℕ → ℝ) (t p : ℝ[X]) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * functional u (p * t^k * (1-t)^(n-k))

lemma positive_mass {c : ℝ} (hr : 0 < R) (hb : ∀ n, |u n| ≤ c * R^n)
    (hp : ∀ k (a : Fin k → ℝ), 0 ≤ hankel u k a) (n : ℕ) {k : ℕ} (hk : k ≤ 2*n) :
    0 ≤ massAt u (coordinate R) 1 (2*n) k := by
  rw [massAt,one_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (even_positive hr hb hp _ _ (by omega))

lemma total (u : ℕ → ℝ) (t p : ℝ[X]) (n : ℕ) :
    (∑ k ∈ range (n+1), massAt u t p n k) = functional u p := by
  have e : p * (t+(1-t))^n = p := by simp
  conv_rhs => rw [← e,add_pow,mul_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [massAt,← nsmul_eq_mul,← map_nsmul,nsmul_eq_mul]
  congr 1
  ring

lemma shift_mass (u : ℕ → ℝ) (t p : ℝ[X]) (n k : ℕ) :
    massAt u t p (n+1) (k+1) * (((k:ℝ)+1)/(n+1)) = massAt u t (p*t) n k := by
  have h : ((n+1).choose (k+1) : ℝ) * (k+1) = (n+1) * (n.choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  rw [massAt,massAt,Nat.add_sub_add_right,pow_succ',← mul_assoc p t]
  field_simp
  linear_combination (functional u (p*t*t^k*(1-t)^(n-k))) * h

end
end MayerRatios.Slit.Compact
