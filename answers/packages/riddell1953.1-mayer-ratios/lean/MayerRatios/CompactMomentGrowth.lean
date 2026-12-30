module

public import MayerRatios.TridiagonalMoments

@[expose] public section

namespace MayerRatios.Slit.Compact

open Filter Topology Finset Polynomial Threshold.Spectral
open scoped Classical
noncomputable section

variable {u : ℕ → ℝ} {C R : ℝ}

/-- Positivity of a Hankel form gives positivity on polynomial squares. -/
lemma positive (hp : ∀ k (a : Fin k → ℝ), 0 ≤ hankel u k a) (p : ℝ[X]) :
    0 ≤ functional u (p^2) := by
  obtain ⟨k,c,rfl⟩ := represent p
  have h := square u c 0
  simp only [pow_zero,mul_one,Nat.add_zero] at h
  rw [sq,h]
  exact hp k c

/-- Multiplying by a fixed polynomial preserves the exponential growth bound. -/
lemma polynomial_growth (hb : ∀ n, |u n| ≤ C * R^n) (p : ℝ[X]) :
    ∃ A : ℝ, ∀ n : ℕ, functional u (p * X^n) ≤ A * R^n := by
  obtain ⟨k,c,rfl⟩ := represent p
  refine ⟨∑ i : Fin k, |c i| * (C * R^i.val),fun n => ?_⟩
  simp only [polynomial,sum_mul,smul_mul_assoc,← pow_add,map_sum,map_smul,monomial_value,
    smul_eq_mul]
  refine sum_le_sum fun i _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_assoc,mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

/-- If a consecutive ratio exceeds r, the square test propagates the larger rate. -/
lemma rate_bound {r A : ℝ} (hr : 0 < r) (v : ℕ → ℝ) (h₀ : 0 ≤ v 0)
    (h : ∀ n, v n ≤ A * r^n)
    (hs : ∀ n (l : ℝ), 0 ≤ v (n+2) - 2*l*v (n+1) + l^2*v n) :
    v 1 ≤ r * v 0 := by
  by_contra! he
  have hc : Continuous (fun x => x * v 0) := continuous_id.mul continuous_const
  have he' : ∀ᶠ l : ℝ in 𝓝[>] r, r < l ∧ l * v 0 < v 1 := by
    filter_upwards [self_mem_nhdsWithin,(hc.continuousWithinAt (x := r)
      (s := Set.Ioi r)).eventually (gt_mem_nhds he)] with l hl he'' using ⟨hl,he''⟩
  obtain ⟨l,hl,ht⟩ := he'.exists
  have hp := hr.trans hl
  have h₁ : 0 < v 1 := (mul_nonneg hp.le h₀).trans_lt ht
  have lower (n : ℕ) : l * v n ≤ v (n+1) := by
    induction n with
    | zero => exact ht.le
    | succ n ih =>
      have h' := mul_le_mul_of_nonneg_left ih hp.le
      linarith only [hs n l,h']
  have iter (n : ℕ) : l^n * v 1 ≤ v (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hp.le).trans (lower _)
  have ht' := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hl)).atTop_mul_const h₁
  obtain ⟨n,hn⟩ := (ht'.eventually (eventually_gt_atTop (A*r))).exists
  change A*r < (l/r)^n * v 1 at hn
  rw [div_pow,div_mul_eq_mul_div,lt_div_iff₀ (pow_pos hr n),mul_assoc,← pow_succ'] at hn
  exact hn.not_ge ((iter n).trans (h _))

/-- The localizing form for the interval of radius R is positive. -/
lemma localize (hr : 0 < R) (hb : ∀ n, |u n| ≤ C * R^n)
    (hp : ∀ k (a : Fin k → ℝ), 0 ≤ hankel u k a) (p : ℝ[X]) :
    0 ≤ functional u (((Polynomial.C R)^2 - X^2) * p^2) := by
  let v := fun n : ℕ => functional u (p^2 * X^(2*n))
  obtain ⟨A,hA⟩ := polynomial_growth hb (p^2)
  have h₀ : 0 ≤ v 0 := by simpa [v] using positive hp p
  have hv (n : ℕ) : v n ≤ A * (R^2)^n := by
    rw [← pow_mul]
    exact hA _
  have hs (n : ℕ) (l : ℝ) : 0 ≤ v (n+2) - 2*l*v (n+1) + l^2*v n := by
    have he := positive hp ((X^2 - Polynomial.C l) * p * X^n)
    have hid : ((X^2 - Polynomial.C l) * p * X^n)^2 =
        p^2 * X^(2*(n+2)) - Polynomial.C (2*l) * (p^2 * X^(2*(n+1))) +
          Polynomial.C (l^2) * (p^2 * X^(2*n)) := by
      rw [map_mul,map_ofNat,map_pow]
      ring
    rw [hid,C_mul',C_mul',map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
    exact he
  have hv₁ := rate_bound (sq_pos_of_pos hr) v h₀ hv hs
  simp only [v,mul_one,mul_zero,pow_zero] at hv₁
  rw [sub_mul,← map_pow,C_mul',map_sub,map_smul,smul_eq_mul,mul_comm (X^2),sub_nonneg]
  exact hv₁

end
end MayerRatios.Slit.Compact
