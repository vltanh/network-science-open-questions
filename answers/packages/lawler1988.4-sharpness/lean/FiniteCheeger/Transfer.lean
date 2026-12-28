module

public import FiniteCheeger.Hub

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

private theorem translated (N : ℕ) (r : ℝ) (f : ℕ → ℝ) (z : ℝ) :
    volume N r (fun i => (f i - z)^2) = volume N r (fun i => (f i)^2) -
      2*z*volume N r f + z^2 * volume N r (fun _ => 1) := by
  have he (i : ℕ) : scale r (i+1) * (f (i+1) - z)^2 =
      scale r (i+1) * (f (i+1))^2 - 2*z*(scale r (i+1)*f (i+1)) +
      z^2 * (scale r (i+1)*1) := by ring
  simp only [volume,he,sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

private theorem shiftedPower (N : ℕ) (r : ℝ) (f : ℕ → ℝ) (z : ℝ) :
    power N r (fun i => f i - z) 0 = power N r f z := by
  simp [power,sub_sub_sub_cancel_right]

/-- The same nonnegative Rayleigh lower bounds hold before and after doubling, `thm:transfer`. -/
theorem transfer {N : ℕ} {r L a : ℝ} (hr : 0 < r) (hu : r < 1)
    (hl : 0 ≤ L) (ha : 0 ≤ a) :
    (∀ f : ℕ → ℝ, a * volume N r (fun i => (f i)^2) ≤ power N r f 0) ↔
      ∀ (f g : ℕ → ℝ) (z : ℝ), total N r L f g z = 0 →
        a * total N r L (fun i => (f i)^2) (fun i => (g i)^2) (z^2) ≤
          power N r f z + power N r g z := by
  constructor
  · intro h f g z hmean
    have h1 := h (fun i => f i - z)
    have h2 := h (fun i => g i - z)
    rw [translated, shiftedPower] at h1 h2
    have hp : 0 < volume N r (fun _ => 1) := by
      unfold volume
      have ho := (pathRates hr hu 0).1
      exact add_pos_of_pos_of_nonneg (by positivity)
        (sum_nonneg fun i _ => mul_nonneg (pathRates hr hu (i+1)).2.1.le zero_le_one)
    have h3 : 0 ≤ a*z^2*(2*volume N r (fun _ => 1)+L) := by positivity
    unfold total at hmean ⊢
    linarith only [h1,h2,h3,congrArg (fun x => a*z*x) hmean]
  intro h f
  have he : total N r L f (fun i => -f i) 0 = 0 := by
    simp [total,volume]
    ring
  have hp : power N r (fun i => -f i) 0 = power N r f 0 := by
    simp [power]
    exact sum_congr rfl fun i _ => by ring
  have h1 := h f (fun i => -f i) 0 he
  simp only [total,neg_sq,hp,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at h1
  linarith only [h1]

end FiniteCheeger
