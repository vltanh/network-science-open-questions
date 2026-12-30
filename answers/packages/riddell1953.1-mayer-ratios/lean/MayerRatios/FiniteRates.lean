module

public import MayerRatios.FiniteRay

@[expose] public section

namespace MayerRatios.Finite

open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

private lemma convolution_complex {u v : ℕ → ℝ}
    (h : LogRates u (fun j => (j+1:ℝ)*v (j+1))) (z : ℂ) (n : ℕ) :
    differentiated (fun j => (u j:ℂ) * z^j) n =
      ∑ i ∈ range (n+1), differentiated (fun j => (v j:ℂ) * z^j) i *
        ((u (n-i):ℂ) * z^(n-i)) := by
  have he := congrArg Complex.ofReal (h n)
  simp only [convolution,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_natCast,Complex.ofReal_sum] at he
  rw [differentiated,← mul_assoc,he,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have e : z^(i+1) * z^(n-i) = z^(n+1) := by
    have := mem_range.mp hi
    rw [← pow_add,show i+1+(n-i) = n+1 by omega]
  rw [←e,differentiated]
  ring

variable {a b : ℕ → ℂ}

private lemma product_rate (ha : Summable a) (hb : Summable b)
    (he : ∀ n, differentiated a n =
      ∑ i ∈ range (n+1), differentiated b i * a (n-i))
    {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt (fun y => ray a y * Complex.exp (-ray b y)) 0 x := by
  obtain ⟨A,hA,hA'⟩ := ray_derivative ha hx
  obtain ⟨B,hB,hB'⟩ := ray_derivative hb hx
  have hs := ray_sum ha ⟨hx.1,hx.2.le⟩
  have hc := hasSum_sum_range_mul_of_summable_norm hB'.summable.norm hs.summable.norm
  rw [hB'.tsum_eq,hs.tsum_eq] at hc
  have e : A = B * ray a x := by
    refine hA'.unique (hc.congr_fun fun n => ?_)
    rw [he,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_mul_mul_comm (differentiated b i) ((x:ℂ)^i),
      ← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  refine (hA.mul hB.neg.cexp).congr_deriv ?_
  simp only [e,Pi.neg_apply]
  ring

private lemma constant_ray {F : ℝ → ℂ} (hc : ContinuousOn F (Set.Icc 0 1))
    (hd : ∀ x ∈ Set.Ico (0:ℝ) 1, HasDerivAt F 0 x) : F 1 = F 0 := by
  have he (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) : F x = F 0 := by
    have h := (convex_Ico (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun y hy => (hd y hy).differentiableAt)
      (fun y hy => by rw [(hd y hy).deriv,norm_zero])
      (show (0:ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) hx
    rwa [zero_mul,norm_le_zero_iff,sub_eq_zero] at h
  have hl : Tendsto F (𝓝[<] (1:ℝ)) (𝓝 (F 1)) :=
    (hc 1 ⟨zero_le_one,le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem
      (Icc_mem_nhdsLT zero_lt_one))
  refine tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
  exact he x hx

/-- The logarithmic recurrence gives a constant product on the open radial
segment. Absolute convergence extends the identity to its endpoint. -/
lemma exponential {u v : ℕ → ℝ} {z : ℂ} (hu : u 0 = 1) (hv : v 0 = 0)
    (h : LogRates u (fun j => (j+1:ℝ)*v (j+1)))
    (ha : Summable (fun n => (u n : ℂ) * z^n))
    (hb : Summable (fun n => (v n : ℂ) * z^n)) :
    (∑' n, (u n:ℂ) * z^n) = Complex.exp (∑' n, (v n:ℂ) * z^n) := by
  have hc := (ray_continuous ha).mul (ray_continuous hb).neg.cexp
  have he := constant_ray hc (fun _ hx => product_rate ha hb (convolution_complex h z) hx)
  simpa only [Pi.mul_apply,Pi.neg_apply,ray_zero,ray_one,hu,hv,Complex.ofReal_one,
    Complex.ofReal_zero,pow_zero,mul_one,neg_zero,Complex.exp_zero,
    Complex.exp_neg,inv_one,mul_inv_eq_one₀ (Complex.exp_ne_zero _)] using he

end
end MayerRatios.Finite
