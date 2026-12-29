module

public import Forecast.Gap

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Forecast

variable {V : Type} [Fintype V]

private lemma telescope (g f : ℕ → ℝ)
    (h : ∀ i, f i ≤ 32*(g i - g (i+1)) + 4*(1/2)^i) (m n : ℕ) :
    mass f m n ≤ 32*(g m - g (m+n)) + 8*((1/2)^m - (1/2)^(m+n)) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_next,Nat.add_succ,pow_succ (1/2:ℝ) (m+n)]
    linarith [h (m+n)]

lemma env_base {r : ℝ} {b : ℕ → ℝ} (hr : 0 < r) (hb : ∀ i, 0 ≤ b i)
    (m : ℕ) : r^m ≤ envelope r b m := by
  induction m with
  | zero => rw [envelope,pow_zero]; linarith [hb 0]
  | succ m ih =>
    rw [envelope,pow_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_left ih hr.le).trans (le_add_of_nonneg_right (hb _))

/-- A telescoping potential bounds the simultaneous demand on every interval. See `thm:tail`. -/
theorem tailBound (r : ℝ) (b s t f g : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hs0 : s 0 ≤ 1) (ht0 : t 0 ≤ b 0)
    (hsn : ∀ i, 2*(s (i+1))^2 ≤ (s i)^2 + s i * t i)
    (htn : ∀ i, 2*t (i+1) ≤ t i + b i)
    (gu : ∀ i, g i ≤ 8*s i) (gl : ∀ i k, -2*s i ≤ g (i+k))
    (hg : ∀ i, f i ≤ 32*(g i - g (i+1)) + 4*(1/2)^i)
    (m n : ℕ) : mass f m n ≤ 1928 * envelope r b m := by
  have h := blockBound r b s t hr hr2 hb hs ht hs0 ht0 hsn htn m
  have l : (1/2:ℝ) ≤ r := by linarith [(ratio hr hr2).1]
  have hm : (1/2:ℝ)^m ≤ r^m := by gcongr
  have hm' := hm.trans (env_base hr hb m)
  linarith [telescope g f hg m n, gu m, gl m n, show (0:ℝ) ≤ (1/2)^(m+n) by positivity]

end Forecast
