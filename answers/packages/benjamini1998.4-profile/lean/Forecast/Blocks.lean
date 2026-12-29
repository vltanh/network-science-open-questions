module

public import Forecast.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Forecast

variable {V : Type} [Fintype V]

lemma ratio {r : ℝ} (hr : 0 < r) (hr2 : 2*r^2 = 1) :
    2/3 ≤ r ∧ r ≤ 3/4 := by
  constructor <;> nlinarith

lemma env_nonneg {r : ℝ} {b : ℕ → ℝ} (hr : 0 < r) (hb : ∀ i, 0 ≤ b i)
    (m : ℕ) : 0 ≤ envelope r b m := by
  induction m with
  | zero => rw [envelope]; linarith [hb 0]
  | succ m ih => rw [envelope]; exact add_nonneg (mul_nonneg hr.le ih) (hb _)

lemma mass_next (f : ℕ → ℝ) (m n : ℕ) :
    mass f m (n+1) = mass f m n + f (m+n) := by
  exact sum_range_succ _ _

lemma mass_first (f : ℕ → ℝ) (m n : ℕ) :
    mass f m (n+1) = f m + mass f (m+1) n := by
  unfold mass
  rw [sum_range_succ']
  simp only [Nat.add_zero]
  rw [add_comm]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [show m + (i+1) = m+1+i by omega])

private lemma rms {r x y z : ℝ} (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 2*z^2 ≤ x^2+x*y) : z ≤ r*x+y/2 := by
  obtain ⟨hl,_⟩ := ratio hr hr2
  apply (mul_self_le_mul_self_iff hz (by positivity : 0 ≤ r*x+y/2)).mpr
  have a := mul_nonneg (show 0 ≤ r-1/2 by linarith) (mul_nonneg hx hy)
  nlinarith [congrArg (fun t : ℝ => t*x^2) hr2, sq_nonneg y]

/-- Normalized second moments are bounded by the discounted envelope. See `lem:blocks`. -/
theorem blockBound (r : ℝ) (b s t : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hs0 : s 0 ≤ 1) (ht0 : t 0 ≤ b 0)
    (hsn : ∀ i, 2*(s (i+1))^2 ≤ (s i)^2 + s i * t i)
    (htn : ∀ i, 2*t (i+1) ≤ t i + b i) (m : ℕ) :
    s m ≤ 6 * envelope r b m := by
  have l := (ratio hr hr2).1
  have key : s m + 3*t m + 3*b m ≤ 6 * envelope r b m := by
    induction m with
    | zero => rw [envelope]; linarith
    | succ m ih =>
      rw [envelope]
      have a := rms hr hr2 (hs m) (ht m) (hs (m+1)) (hsn m)
      have h := mul_le_mul_of_nonneg_left ih hr.le
      have t1 := mul_le_mul_of_nonneg_right l (ht m)
      have b1 := mul_le_mul_of_nonneg_right l (hb m)
      linarith [htn m,hb m,hb (m+1)]
  linarith [hb m,ht m]

end Forecast
