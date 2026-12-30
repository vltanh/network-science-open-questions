module

public import MayerRatios.ValueSeries

@[expose] public section

namespace MayerRatios

open Filter Topology Finset
open scoped Classical
noncomputable section

namespace Value

open Negative Soft

variable {d : ℕ} {f : Space d → ℝ}

private lemma forward_identity {u q : ℕ → ℝ} (hq : ∀ n : ℕ, (n+1:ℝ)*q n = u n) (n : ℕ) :
    2 * forward (convolution q u) n = (n+1:ℝ) * forward (convolution q q) n := by
  cases n with
  | zero => simp [forward]
  | succ n =>
    have he : (∑ i ∈ range (n+1), q i * u (n-i)) =
        ∑ i ∈ range (n+1), q (n-i) * u i := by
      rw [← sum_range_reflect (fun i => q i * u (n-i)) (n+1)]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
    simp only [forward,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,convolution]
    rw [two_mul]
    nth_rw 1 [he]
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [← hq i,← hq (n-i),Nat.cast_sub h,Nat.cast_succ]
    ring

/-- Subtracting marked edges from marked vertices counts unrooted trees. -/
private lemma unrooted {u : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : HasSum (fun n => u n*r^(n+1)/(n+1:ℝ)) 2)
    (hc : ∀ n, let q := fun j : ℕ => u j / (j+1:ℝ)
      u n = q n + forward (convolution q u) n / 2) :
    HasSum (fun n => u n*r^(n+1)/(n+1:ℝ)/(n+1:ℝ)) 1 := by
  let q := fun j : ℕ => u j / (j+1:ℝ)
  have hq (n : ℕ) : (n+1:ℝ)*q n = u n := mul_div_cancel₀ _ (by positivity)
  have h (n : ℕ) : q n - forward (convolution q q) n / 4 = q n / (n+1:ℝ) := by
    rw [eq_div_iff (by positivity)]
    have h₀ : u n = q n + forward (convolution q u) n / 2 := hc n
    linarith only [h₀,forward_identity hq n,hq n]
  have hv : HasSum (fun n => q n * r^n) (2/r) := by
    refine (hs.div_const r).congr_fun fun n => ?_
    unfold q
    rw [pow_succ]
    field_simp
  have hc' := (shift (cauchy hv hv)).mul_left r
  have he : r * (r*(2/r*(2/r))) = 4 := by field_simp; ring
  rw [he] at hc'
  have hh := hs.sub (hc'.div_const 4)
  rw [show (2:ℝ)-4/4 = 1 by norm_num] at hh
  refine hh.congr_fun fun n => ?_
  have h₀ : u n*r^(n+1)/(n+1:ℝ) = q n * (r^n*r) := by unfold q; rw [pow_succ]; ring
  rw [h₀]
  have h₁ := congrArg (· * (r^n*r)) (h n)
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁]

private lemma free_sum :
    HasSum (fun n => free n * ((Real.exp 1)⁻¹)^(n+1) / (n+1:ℝ)) (1/2) := by
  let g : Space 1 → ℝ := fun x => if |x 0| < 1 then 1 else 0
  obtain ⟨hf,_,hc,hg⟩ := hardRods zero_lt_one
  have hs := (edgeSum (by decide) hf).1
  rw [hg,inv_div] at hs
  have hp : HasSum (fun n => rooted g n * (2/Real.exp 1)^(n+1)/(n+1:ℝ)) 2 := by
    exact hs.hasSum_iff.mpr (rodPressure zero_lt_one).2
  have h := unrooted (by positivity) hp (rodRecursion zero_lt_one)
  refine (h.div_const 2).congr_fun fun n => ?_
  unfold g free
  rw [hc n,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_pow,inv_pow,pow_succ (2:ℝ)]
  field_simp

private lemma coeff_le_free (hf : Repulsive f) (n : ℕ) : rooted f n ≤ free n := by
  rw [← free_count,rooted,tsum_fintype]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun t _ => (t.integral_range hf).2) (by positivity)

end Value

open Value

/-- Comparison with the unrooted Cayley series, followed by the radial tail. -/
theorem pressureCeiling {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let u := rooted f
    edgePressure u (Real.exp 1)⁻¹ ≤ 1/2 ∧
      edgePressure u (growth f)⁻¹ ≤ 1/2 + 2 * Real.sqrt (2 * (1 - growth f / Real.exp 1)) := by
  intro u
  have hg : 0 < growth f := Real.exp_pos _
  have hr : (Real.exp 1)⁻¹ < (growth f)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos _) hg).mpr (strictGrowth hd hf).2.2
  have hs : edgePressure u (Real.exp 1)⁻¹ ≤ 1/2 := by
    refine hasSum_le ?_ (inside_sum hd hf (inv_pos.mpr (Real.exp_pos _)).le hr.le).hasSum free_sum
    intro n
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coeff_le_free hf n) (by positivity)) (by positivity)
  have h := Negative.pressure_increment (coeff hd hf)
    (fun x hx => (Away.rooted_has hd hf hx.1 hx.2).1)
    (fun x hx => (uniformEdge hd hf x hx.1 hx.2).2.2)
    (edgeSum hd hf).1 ⟨(inv_pos.mpr (Real.exp_pos _)).le,hr⟩
  rw [div_inv_eq_mul,mul_comm (Real.exp 1)⁻¹,← div_eq_mul_inv] at h
  exact ⟨hs,sub_le_iff_le_add'.mp h |>.trans (add_le_add_left hs _)⟩

end
end MayerRatios
