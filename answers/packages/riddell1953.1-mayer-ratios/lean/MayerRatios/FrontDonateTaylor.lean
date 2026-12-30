module

public import MayerRatios.FrontDonateStep

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

namespace Donation

/-- Coefficients grouped by the number of removed sites. -/
def minor (f a b : Space d → ℝ) (x : Space d) (n k : ℕ) (t : ℝ) :=
  ∑ j ∈ range (n+1), level f b x (n-j) (k+j) a * (t^j / j.factorial)

lemma base (f a b : Space d → ℝ) (x : Space d) (n k : ℕ) :
    minor f a b x n k 0 = level f b x n k a := by
  unfold minor
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))]
  · simp
  intro j _ hj
  simp [zero_pow hj]

lemma poly_deriv (f a b : Space d → ℝ) (x : Space d) (n k : ℕ) (t : ℝ) :
    HasDerivAt (minor f a b x (n+1) k) (minor f a b x n (k+1) t) t := by
  have he : minor f a b x (n+1) k = fun s =>
      level f b x (n+1) k a +
      ∑ j ∈ range (n+1), level f b x (n-j) (k+1+j) a *
        (s^(j+1) / (j+1).factorial) := by
    ext s
    rw [minor, sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      Nat.sub_zero, Nat.add_zero, Nat.add_sub_add_right, Nat.add_right_comm k 1]
    rw [add_comm]
    simp [Nat.add_assoc]
  rw [he]
  refine HasDerivAt.const_add _ (HasDerivAt.fun_sum ?_)
  intro j _
  apply HasDerivAt.const_mul
  have h := (hasDerivAt_pow (j+1) t).div_const ((j+1).factorial:ℝ)
  convert h using 1
  rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]

lemma compare {u v du dv : ℝ → ℝ} (ht : 0 ≤ t)
    (hu : ∀ r : ℝ, 0 ≤ r → HasDerivAt u (du r) r)
    (hv : ∀ r : ℝ, 0 ≤ r → HasDerivAt v (dv r) r)
    (h₀ : u 0 = v 0) (hle : ∀ r, 0 ≤ r → du r ≤ dv r) : u t ≤ v t := by
  rcases ht.eq_or_lt with rfl|ht
  · exact h₀.le
  have hd (r) (hr : 0 ≤ r) := (hv r hr).sub (hu r hr)
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (v-u) (fun r => dv r - du r) ht
    (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt) (fun r hr => hd r hr.1.le)
  have hs := (sub_nonneg.mpr (hle r hr.1.le)).trans_eq he
  simpa [h₀] using ((le_div_iff₀ (sub_pos.mpr ht)).mp hs)

lemma minor_le (hf : Repulsive f) (ha : mild a) (hb : mild b) (x : Space d)
    (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    minor f a b x n k t ≤ level f b x n k (mix a b t) := by
  induction n generalizing t k with
  | zero =>
    have h (s : ℝ) : level f b x 0 k (mix a b s) = level f b x 0 k a := by
      simp [level,body]
    simp [minor,h]
  | succ n ih =>
    refine compare (du:=minor f a b x n (k+1)) (dv:=slope f a b x (n+1) k) ht
      (fun r _ => poly_deriv f a b x n k r)
      (fun r hr => level_deriv hf ha hb x (n+1) k hr) ?_
      (fun r hr => (ih (k+1) hr).trans (slope_lower hf ha hb x n k hr))
    rw [base, show mix a b 0 = a by ext; simp [mix]]

end Donation

end
end MayerRatios.Front
