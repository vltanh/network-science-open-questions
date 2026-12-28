module

public import ExcessClock.Threshold

@[expose] public section
open Finset Filter Function Real Topology
open scoped Classical
noncomputable section

namespace ExcessClock


/-- Exact survival mixture for the independent excess threshold. See `thm:law`. -/
theorem splitLaw {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C T : Ω → ℕ)
    (R M : Ω → ℕ → ℕ) (m : ℕ)
    (hr : ∀ a j, m < C a → (m < M a j ↔ R a m < j+2))
    (ht : tail w T m = filtered w C R m) :
    HasSum (fun j => atom j * tail w (capped C M j) m)
      (tail w T m - q * tail w C m) := by
  have h (a : Ω) (_ : a ∈ univ) : HasSum
      (fun j => atom j * (w a * (if m < capped C M j a then 1 else 0)))
      (w a * (if m < C a then ratio (R a m) else 0) -
        q * (w a * (if m < C a then 1 else 0))) := by
    by_cases ha : m < C a
    · rw [ite_eq_left ha, ite_eq_left ha, mul_one, mul_comm q, ← mul_sub]
      refine ((thresholds.2 (R a m)).mul_left (w a)).congr_fun fun j => ?_
      simp [capped, lt_min_iff, ha, hr a j ha, mul_ite, mul_comm]
    · simp [capped, lt_min_iff, ha, hasSum_zero]
  have hs := hasSum_sum h
  rw [sum_sub_distrib, ← mul_sum] at hs
  rw [ht]
  refine hs.congr_fun fun j => ?_
  rw [tail, mul_sum]

lemma sum_tail {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (T : Ω → ℕ)
    (b : ℕ) (h : ∀ a, T a ≤ b) : ∑ m ∈ range b, tail w T m = expected w T := by
  unfold tail expected
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, sum_boole, show (range b).filter (fun m => m < T a) = range (T a) from ?_, card_range]
  ext m
  simp only [mem_filter, mem_range]
  exact and_iff_right_of_imp (fun hm => lt_of_lt_of_le hm (h a))

/-- Exact mean of the game as a sum of capped hitting times. See `thm:mean`. -/
theorem splitMean {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C T : Ω → ℕ)
    (R M : Ω → ℕ → ℕ)
    (hr : ∀ m a j, m < C a → (m < M a j ↔ R a m < j+2))
    (ht : ∀ m, tail w T m = filtered w C R m) :
    HasSum (fun j => atom j * expected w (capped C M j))
      (expected w T - q * expected w C) := by
  let b := max (univ.sup T) (univ.sup C)
  have ht' (a : Ω) : T a ≤ b := le_trans (le_sup (mem_univ a)) (le_max_left _ _)
  have hc (a : Ω) : C a ≤ b := le_trans (le_sup (mem_univ a)) (le_max_right _ _)
  have hs := hasSum_sum (s := range b)
    (fun m _ => splitLaw w C T R M m (hr m) (ht m))
  rw [sum_sub_distrib, ← mul_sum, sum_tail w T b ht', sum_tail w C b hc] at hs
  refine hs.congr_fun fun j => ?_
  have hcap (a : Ω) : capped C M j a ≤ b := (min_le_left _ _).trans (hc a)
  rw [← mul_sum, sum_tail w _ b hcap]

end ExcessClock
