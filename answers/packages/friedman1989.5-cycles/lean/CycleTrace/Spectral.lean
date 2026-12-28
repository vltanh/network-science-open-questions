module

public import CycleTrace.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CycleTrace

/-- Passage from directed edges to a vertex eigenfunction. See `lem:projection`. -/
theorem projection {V E : Type} (star : V → Finset E) (head : E → V)
    (rev : E → E) (f : E → ℝ) (F : V → ℝ) (t : ℝ) (v : V) (ht : 1 < t)
    (hi : ∀ e, rev (rev e) = e) (hv : ∀ e ∈ star v, head (rev e) = v)
    (hs : ∑ e ∈ star v, f e = F v)
    (he : ∀ e, t * f e = F (head e) - f (rev e)) :
    ∑ e ∈ star v, F (head e) = (t + ((star v).card - (1:ℝ))/t) * F v := by
  have hreverse : t * (∑ e ∈ star v, f (rev e)) = ((star v).card - (1:ℝ)) * F v := by
    rw [mul_sum]
    calc
      _ = ∑ e ∈ star v, (F v - f e) := by
        apply sum_congr rfl
        intro e h
        rw [he, hi, hv e h]
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hs]; ring
  have hmain : (∑ e ∈ star v, F (head e)) =
      t * F v + ∑ e ∈ star v, f (rev e) := by
    rw [← hs, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [he, sub_add_cancel]
  rw [hmain, add_mul, div_mul_eq_mul_div, ← hreverse]
  have ht' : t ≠ 0 := by linarith
  field_simp

/-- The contribution on a partial matching is bounded by the product of fiber norms. See `lem:push`. -/
theorem push {I : Type} (s : Finset I) (u v : I → ℝ) (a b : ℝ)
    (hx : ∑ i ∈ s, (u i)^2 ≤ a) (hy : ∑ i ∈ s, (v i)^2 ≤ b) :
    ∑ i ∈ s, u i * v i ≤ Real.sqrt a * Real.sqrt b := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt s u v).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- A bulk and a rare-event moment bound give a common lower bound. See `lem:geometric`. -/
theorem geometric (a b n v : ℝ) (i k : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 < n) (h1 : n * a^k ≤ v) (h2 : b^k ≤ n^i * v) :
    (a^i * b)^k ≤ v^(i+1) := by
  have hv := (show 0 ≤ n * a^k by positivity).trans h1
  apply le_of_mul_le_mul_left _ (pow_pos hn i)
  calc
    _ = (n * a^k)^i * b^k := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k i, mul_assoc]
    _ ≤ v^i * (n^i * v) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- The balancing inequality for the even moment envelope. See `lem:balance`. -/
theorem balance (a b w : ℝ) (i k : ℕ) (ha : 0 < a) (hb : 0 ≤ b)
    (_hw : 0 < w) (h : a^i * b ≤ w^(i+1)) :
    b^k ≤ ((w/a)^k)^i * w^k := by
  calc
    b^k ≤ ((w/a)^i * w)^k := by
      apply pow_le_pow_left₀ hb
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha i), mul_comm b, ← pow_succ]
      exact h
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i k]

end CycleTrace
