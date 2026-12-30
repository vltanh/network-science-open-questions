module

public import MayerRatios.CompactMomentWeights

@[expose] public section

namespace MayerRatios.Slit.Compact

open Filter Topology Finset Polynomial Threshold.Spectral
open scoped Classical
noncomputable section

/-- Moments on the Bernstein grid. -/
def grid (u : ℕ → ℝ) (t p : ℝ[X]) (r n : ℕ) :=
  ∑ k ∈ range (n+1), massAt u t p n k * ((k:ℝ)/n)^r

lemma grid_step (u : ℕ → ℝ) (t p : ℝ[X]) (r n : ℕ) :
    grid u t p (r+1) (n+1) =
      ∑ k ∈ range (n+1), massAt u t (p*t) n k * (((k:ℝ)+1)/(n+1))^r := by
  rw [grid,sum_range_succ']
  simp only [Nat.cast_zero,zero_div,zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero,
    Nat.cast_add,Nat.cast_one]
  exact sum_congr rfl fun k _ => by rw [pow_succ',← mul_assoc,shift_mass]

def factor (r i n : ℕ) : ℝ :=
  ((n:ℝ)/(n+1))^i * (1/(n+1:ℝ))^(r-i) * r.choose i

lemma expand_grid (u : ℕ → ℝ) (t p : ℝ[X]) (r : ℕ) {n : ℕ} (hn : 0 < n) :
    grid u t p (r+1) (n+1) = ∑ i ∈ range (r+1), factor r i n * grid u t (p*t) i n := by
  rw [grid_step]
  simp only [grid,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have he : ((k:ℝ)+1)/(n+1) = ((k:ℝ)/n)*(n/(n+1):ℝ) + 1/(n+1:ℝ) := by
    field_simp
  rw [he,add_pow,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [factor,mul_pow]
  ring

lemma factor_limit {r i : ℕ} (hi : i ≤ r) :
    Tendsto (factor r i) atTop (𝓝 (if i = r then 1 else 0)) := by
  have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h₁ := hu.const_div_atTop (1:ℝ)
  have h₂ : Tendsto (fun n : ℕ => (n:ℝ)/(n+1)) atTop (𝓝 1) := by
    have ht := tendsto_const_nhds (x := (1:ℝ)) |>.sub h₁
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp
    field_simp
    ring
  have ht := ((h₂.pow i).mul (h₁.pow (r-i))).mul_const (r.choose i:ℝ)
  unfold factor
  rcases hi.eq_or_lt with h|h
  · subst i
    simpa using ht
  simpa [h.ne,zero_pow (Nat.sub_ne_zero_of_lt h)] using ht

/-- Convergence on monomials follows by lowering the degree in the binomial sum. -/
lemma grid_limit (u : ℕ → ℝ) (t p : ℝ[X]) (r : ℕ) :
    Tendsto (grid u t p r) atTop (𝓝 (functional u (p*t^r))) := by
  induction r using Nat.strong_induction_on generalizing p with
  | ind r ih =>
    cases r with
    | zero =>
      unfold grid
      simp only [pow_zero,mul_one,total]
      exact tendsto_const_nhds
    | succ r =>
      rw [← tendsto_add_atTop_iff_nat 1]
      have ht := tendsto_finsetSum (range (r+1)) fun i hi =>
        (factor_limit (Nat.le_of_lt_succ (mem_range.mp hi))).mul
          (ih i (mem_range.mp hi) (p*t))
      have he : (∑ i ∈ range (r+1), (if i = r then (1:ℝ) else 0) *
          functional u (p*t*t^i)) = functional u (p*t^(r+1)) := by
        simp [ite_mul,pow_succ' t r,mul_assoc]
      rw [he] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (expand_grid u t p r hn).symm

end
end MayerRatios.Slit.Compact
