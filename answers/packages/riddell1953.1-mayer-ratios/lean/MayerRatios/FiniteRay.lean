module

public import MayerRatios.FiniteBulk

@[expose] public section

namespace MayerRatios.Finite

open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

/-- Parameterize the segment from the origin to the evaluation point.
The complex powers of that point are included in c. -/
def ray (c : ℕ → ℂ) (x : ℝ) : ℂ := ∑' n, c n * (x:ℂ)^n

def differentiated (c : ℕ → ℂ) (n : ℕ) := (n+1:ℂ) * c (n+1)

variable {c : ℕ → ℂ} {x : ℝ}

lemma ray_zero (c : ℕ → ℂ) : ray c 0 = c 0 := by
  rw [ray,tsum_eq_single 0]
  · simp
  intro n hn
  simp [zero_pow hn]

lemma ray_one (c : ℕ → ℂ) : ray c 1 = ∑' n, c n := by simp [ray]

private lemma ray_norm (c : ℕ → ℂ) (n : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖c n * (x:ℂ)^n‖ ≤ ‖c n‖ := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hx.1]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)

lemma ray_sum (h : Summable c) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n => c n * (x:ℂ)^n) (ray c x) :=
  (Summable.of_norm_bounded h.norm (fun n => ray_norm c n hx)).hasSum

lemma ray_continuous (h : Summable c) : ContinuousOn (ray c) (Set.Icc 0 1) :=
  continuousOn_tsum (f := fun n (y : ℝ) => c n * (y:ℂ)^n)
    (fun _ => by fun_prop) h.norm (fun n _ hy => ray_norm c n hy)

private def velocity (c : ℕ → ℂ) (n : ℕ) (x : ℝ) :=
  c n * ((n:ℂ) * (x:ℂ)^(n-1))

private lemma velocity_bound (h : Summable c) {b : ℝ} (hb : 0 < b)
    (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-b) b) :
    ‖velocity c n y‖ ≤ (∑' i, ‖c i‖) * ((n:ℝ) * b^n / b) := by
  cases n with
  | zero => simp [velocity]
  | succ n =>
    have hy' : ‖y‖ ≤ b := by rw [Real.norm_eq_abs]; exact (abs_lt.mpr hy).le
    rw [velocity,norm_mul,norm_mul,norm_pow,Complex.norm_real,Nat.add_sub_cancel,
      Complex.norm_natCast,pow_succ b,← mul_assoc _ (b^n) b,mul_div_cancel_right₀ _ hb.ne']
    exact mul_le_mul (h.norm.le_tsum _ (fun _ _ => norm_nonneg _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' _) (by positivity))
      (by positivity) (by positivity)

lemma ray_derivative (h : Summable c) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    ∃ a, HasDerivAt (ray c) a x ∧
      HasSum (fun n => differentiated c n * (x:ℂ)^n) a := by
  obtain ⟨b,hxb,hb⟩ := exists_between hx.2
  have hb' := hx.1.trans_lt hxb
  have hx' : x ∈ Set.Ioo (-b) b := ⟨by linarith [hx.1],hxb⟩
  have hn : ‖b‖ < 1 := by rw [Real.norm_of_nonneg hb'.le]; exact hb
  have major : Summable (fun n : ℕ => (∑' i, ‖c i‖) * ((n:ℝ)*b^n/b)) := by
    simpa using ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).div_const b).mul_left
      (∑' i, ‖c i‖)
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun n (y : ℝ) => c n * (y:ℂ)^n) (g' := velocity c)
    major isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n (y:ℂ)).comp_ofReal.const_mul (c n))
    (velocity_bound h hb') hx' (ray_sum h ⟨hx.1,hx.2.le⟩).summable hx'
  have hs := Summable.of_norm_bounded major (fun n => velocity_bound h hb' n x hx')
  refine ⟨_,hd,?_⟩
  rw [hs.tsum_eq_zero_add,show velocity c 0 x = 0 by simp [velocity],zero_add]
  refine ((summable_nat_add_iff 1).mpr hs).hasSum.congr_fun ?_
  intro n
  simp only [differentiated,velocity,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

end
end MayerRatios.Finite
