module

public import ClusterLaw.Transfer

@[expose] public section
open Finset
open Filter PowerSeries
open scoped Classical
noncomputable section

namespace ClusterLaw


private def term (a : ℝ) (k : ℕ) (z : ℂ) : ℂ := (weight a k : ℂ) * z^k

private theorem c_zero {a : ℝ} (ha : 0 ≤ a) : weight a 0 = 0 := by
  obtain ⟨f,hf⟩ := existence a ha
  rw [first ha hf, coeff_zero_eq_constantCoeff,initial hf]

private theorem bound {a : ℝ} (ha : 0 < a) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖term a k z‖ ≤ weight a k := by
  have hp := (moment a ha).1 k
  rw [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_right hp (pow_le_one₀ (norm_nonneg _) hz)

private theorem absolute {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun k => ‖term a k z‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k =>
    (bound ha k hz).trans ?_) (moment a ha).2.1
  cases k with
  | zero => simp [c_zero ha.le]
  | succ k =>
    exact le_mul_of_one_le_left ((moment a ha).1 _) (Nat.one_le_cast.mpr (by omega))

/-- The first moment gives a uniform error bound on the closed unit disk. See `thm:truncation`. -/
theorem truncation (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖law a z - ∑ k ∈ range N, (weight a k : ℂ)*z^k‖ ≤ 1/(a*N) := by
  obtain ⟨hp,hm,hb⟩ := moment a ha
  have ht := (absolute ha hz).of_norm.sum_add_tsum_nat_add N
  change ‖(∑' k, term a k z) - ∑ k ∈ range N, term a k z‖ ≤ _
  rw [← ht,add_sub_cancel_left]
  have hs := (summable_nat_add_iff N).mpr (absolute ha hz)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [le_div_iff₀' (by positivity),mul_assoc]
  refine le_trans ?_ hb
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  rw [← tsum_mul_left]
  have h₁ : Summable (fun k : ℕ => ((k+N:ℕ):ℝ)*weight a (k+N)) :=
    (summable_nat_add_iff N).mpr hm
  refine le_trans (Summable.tsum_le_tsum ?_ (hs.mul_left (N:ℝ)) h₁) ?_
  · intro k
    exact mul_le_mul (by exact_mod_cast Nat.le_add_left N k) (bound ha _ hz)
      (norm_nonneg _) (by positivity)
  rw [← hm.sum_add_tsum_nat_add N]
  exact le_add_of_nonneg_left (sum_nonneg fun k _ => mul_nonneg (by positivity) (hp _))

private def derivTerm (a : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (weight a k:ℂ) * ((k:ℂ)*z^(k-1))

private theorem derivBound {a : ℝ} (ha : 0 < a) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖derivTerm a k z‖ ≤ k*weight a k := by
  have hp := (moment a ha).1 k
  rw [derivTerm,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp,
    Complex.norm_natCast,norm_pow,mul_comm (k:ℝ) (weight _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) hz)) hp

private theorem derivativeLaw {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (law a) (∑' k, derivTerm a k z) z := by
  have hy : z ∈ Metric.ball (0:ℂ) 1 := by simpa using hz
  refine hasDerivAt_tsum_of_isPreconnected (g := term a) (g' := derivTerm a)
    (moment a ha).2.1 Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun k y _ => (hasDerivAt_pow k y).const_mul (weight a k:ℂ))
    (fun k y h => derivBound ha k (by simpa using (Metric.mem_ball.mp h).le))
    hy (absolute ha hz.le).of_norm hy

private theorem power_coeff {a : ℝ} (ha : 0 < a) (k : ℕ) (z : ℂ) :
    term a k z + a*((k:ℂ)*term a k z) =
      (if k = 1 then z else 0) +
      a * ∑ p ∈ antidiagonal k, ((p.1:ℂ)*term a p.1 z) * term a p.2 z := by
  have h := congrArg (coeff k) ((solution a ha.le _).mpr rfl)
  rw [mul_assoc (C a) _ (mk _),map_add,map_add,coeff_mk,coeff_C_mul,euler_coeff,coeff_mk,
      coeff_X,coeff_C_mul,PowerSeries.coeff_mul] at h
  simp only [euler_coeff,coeff_mk] at h
  have hc := congrArg (fun r : ℝ => (r:ℂ)*z^k) h
  push_cast at hc
  unfold term
  rw [add_mul,mul_assoc,mul_assoc] at hc
  rw [hc,add_mul,mul_assoc,Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ (congrArg ((a:ℂ)*·) ?_)
  · by_cases h₀ : k = 1 <;> simp [h₀]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp,pow_add]
  ring

/-- The matrix series solves the differential equation throughout the open disk. See `thm:differential`. -/
theorem differential (a : ℝ) (ha : 0 < a) (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (law a) z ∧
      law a z + a*z*(1-law a z)*deriv (law a) z = z := by
  have hd := derivativeLaw ha hz
  refine ⟨hd.differentiableAt,?_⟩
  let D (k : ℕ) := (k:ℂ)*term a k z
  let H (k : ℕ) := ∑ p ∈ antidiagonal k, D p.1 * term a p.2 z
  have hD : Summable (fun k => ‖D k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (moment a ha).2.1
    unfold D
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (bound ha k hz.le) (by positivity)
  have ht := absolute ha hz.le
  have hH : Summable H := (summable_norm_sum_mul_antidiagonal_of_summable_norm hD ht).of_norm
  have h₁ : Summable (fun k : ℕ => if k = 1 then z else 0) :=
    (hasSum_ite_eq 1 z).summable
  have hu := tsum_congr (L := SummationFilter.unconditional ℕ) (fun k => power_coeff ha k z)
  change (∑' k, (term a k z + (a:ℂ)*D k)) =
      ∑' k : ℕ, ((if k = 1 then z else (0:ℂ)) + a*H k) at hu
  rw [ht.of_norm.tsum_add (hD.of_norm.mul_left _),h₁.tsum_add (hH.mul_left _),
    tsum_ite_eq 1 (fun _ => z),tsum_mul_left,tsum_mul_left] at hu
  have hm : (∑' k, H k) = (∑' k, D k) * law a z :=
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hD ht).symm
  have he : (∑' k, D k) = z * deriv (law a) z := by
    rw [hd.deriv,← tsum_mul_left]
    apply tsum_congr
    intro k
    cases k with
    | zero => simp [D,derivTerm]
    | succ k =>
      unfold D term derivTerm
      rw [pow_succ,Nat.add_sub_cancel]
      ring
  rw [hm,he] at hu
  change law a z + _ = _ at hu
  linear_combination hu

/-- With no proposed edges every component is a singleton. See `prop:zero`. -/
theorem zeroParameter (z : ℂ) : law 0 z = z := by
  have h : equation 0 X := by simp [equation]
  have hx (k : ℕ) : weight 0 k = if k = 1 then 1 else 0 := by
    rw [first le_rfl h,coeff_X]
  unfold law
  rw [tsum_eq_single 1]
  · simp [hx]
  intro k hk
  simp [hx,hk]

end ClusterLaw
