module

public import ExcessClock.Transfer

public section
open Finset Filter Function Real Topology
open ExcessClock
open scoped Classical

namespace ExcessClockChallenge

theorem ratios :
    ratio 0 = 1 ∧ ratio 1 = 1 ∧
    ∀ j : ℕ, ratio (j+2) =
      ratio (j+1) * ((j+1 : ℝ)*(j+2 : ℝ)) / ((j+1 : ℝ)*(j+2 : ℝ)+5/36) := by
  exact ExcessClock.ratios

theorem massLimit : Tendsto ratio atTop (𝓝 q) := by
  exact ExcessClock.massLimit

theorem thresholds :
    (∀ j : ℕ, 0 ≤ atom j ∧ atom j ≤ 5 / (36*(j+1 : ℝ)*(j+2 : ℝ))) ∧
    (∀ r : ℕ, HasSum (fun j : ℕ => if r < j+2 then atom j else 0) (ratio r - q)) := by
  exact ExcessClock.thresholds

theorem splitLaw {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C T : Ω → ℕ)
    (R M : Ω → ℕ → ℕ) (m : ℕ)
    (hr : ∀ a j, m < C a → (m < M a j ↔ R a m < j+2))
    (ht : tail w T m = filtered w C R m) :
    HasSum (fun j => atom j * tail w (capped C M j) m)
      (tail w T m - q * tail w C m) := by
  exact ExcessClock.splitLaw w C T R M m hr ht

theorem splitMean {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C T : Ω → ℕ)
    (R M : Ω → ℕ → ℕ)
    (hr : ∀ m a j, m < C a → (m < M a j ↔ R a m < j+2))
    (ht : ∀ m, tail w T m = filtered w C R m) :
    HasSum (fun j => atom j * expected w (capped C M j))
      (expected w T - q * expected w C) := by
  exact ExcessClock.splitMean w C T R M hr ht

theorem meanStep (r : ℕ) (hr : 0 < r) :
    u (r+1) = u r * (r-1/3 : ℝ) * (r+1/6 : ℝ) / ((r-1/2 : ℝ) * r) := by
  exact ExcessClock.meanStep r hr

theorem term (j : ℕ) : atom j * u (j+2) / 2 = (5 * u 2 / 154) * coeff j := by
  exact ExcessClock.term j

theorem majorant :
    Summable (fun j : ℕ => atom j * (j+2 : ℝ)^(1/3 : ℝ)) := by
  exact ExcessClock.majorant

theorem coefficientSum :
    Summable coeff ∧ HasSum (fun j => atom j * u (j+2) / 2) correction := by
  exact ExcessClock.coefficientSum

theorem transfer (T C : ℕ → ℝ) (H : ℕ → ℕ → ℝ) (c : ℝ)
    (hm : ∀ n, HasSum (fun j => atom j * H n j) (T n - q * C n))
    (hc : Tendsto (fun n => scaled n (C n - c * late n)) atTop (𝓝 0))
    (hh : ∀ j, Tendsto (fun n => scaled n (H n j)) atTop (𝓝 (u (j+2))))
    (hb : ∃ A : ℝ, ∀ n j, |scaled n (H n j)| ≤ A * (j+2 : ℝ)^(1/3 : ℝ)) :
    Tendsto (fun n => (T n - (n : ℝ)/2 - q * c * late n) / (n : ℝ)^(2/3 : ℝ))
      atTop (𝓝 correction) := by
  exact ExcessClock.transfer T C H c hm hc hh hb

theorem duration {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (w : ∀ n, Ω n → ℝ)
    (C T : ∀ n, Ω n → ℕ) (R M : ∀ n, Ω n → ℕ → ℕ) (c : ℝ)
    (hr : ∀ n m a j, m < C n a → (m < M n a j ↔ R n a m < j+2))
    (ht : ∀ n m, tail (w n) (T n) m = filtered (w n) (C n) (R n) m)
    (hc : Tendsto (fun n => scaled n (expected (w n) (C n) - c * late n)) atTop (𝓝 0))
    (hh : ∀ j, Tendsto
      (fun n => scaled n (expected (w n) (capped (C n) (M n) j))) atTop (𝓝 (u (j+2))))
    (hb : ∃ A : ℝ, ∀ n j, |scaled n (expected (w n) (capped (C n) (M n) j))| ≤
      A * (j+2 : ℝ)^(1/3 : ℝ)) :
    Tendsto (fun n => (expected (w n) (T n) - (n : ℝ)/2 - q * c * late n) / (n : ℝ)^(2/3 : ℝ))
      atTop (𝓝 correction) := by
  exact ExcessClock.duration w C T R M c hr ht hc hh hb

end ExcessClockChallenge
