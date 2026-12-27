module

public import SnowballReplay.Closure

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

variable {a : ℝ}

/-- When the mean transform vanishes on positive trial numbers, the
value at zero controls the whole function. -/
theorem triangular (ha : 0 < a) (f : ℕ → ℝ) (h₀ : f 0 = 0)
    (he : ∀ n, 0 < n → binomial a n f = 0) (n : ℕ) : f n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · rwa [h]
    have e := he n (Nat.pos_of_ne_zero h)
    rw [binomial, sum_range_succ] at e
    have hz : ∑ i ∈ range n, (n.choose i : ℝ) * (a^i * (1-a)^(n-i) * f i) = 0 :=
      sum_eq_zero fun i hi => by rw [ih i (mem_range.mp hi),mul_zero,mul_zero]
    simp only [hz,zero_add,Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,
      mul_one,one_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ ha.ne')

theorem inverse_transform (ha : 0 < a) (f g : ℕ → ℝ)
    (h₀ : f 0 = g 0) (he : ∀ n, 0 < n → binomial a n f = binomial a n g) (n : ℕ) :
    f n = g n := by
  apply sub_eq_zero.mp
  refine triangular ha (fun i => f i - g i) (sub_eq_zero.mpr h₀) ?_ n
  intro j hj
  simp only [binomial,mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr (he j hj)

theorem binomial_add (a : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    binomial a n (fun i => f i + g i) = binomial a n f + binomial a n g := by
  simp only [binomial,mul_add,sum_add_distrib]

theorem binomial_scale (a : ℝ) (n : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    binomial a n (fun i => f i * c) = binomial a n f * c := by
  simp only [binomial,sum_mul,mul_assoc]

/-- Inversion at zero coverage, for a fixed outside seed count. -/
theorem no_coverage (ha : 0 < a) (f : ℕ → ℝ)
    (he : ∀ n, 0 < n → binomial a n f = n) (x : ℕ) :
    f x = x / a + (-(1-a)/a)^x * f 0 := by
  refine inverse_transform ha f (fun i => i / a + (-(1-a)/a)^i * f 0) (by simp) ?_ x
  intro n hn
  have hb : binomial a n (fun i => i / a) = n := by
    simpa only [zero_add] using inverse_mean ha n 0
  rw [he n hn,binomial_add,hb,binomial_scale,binomial_geometric,
    mul_div_cancel₀ _ ha.ne',add_neg_cancel,zero_pow hn.ne',zero_mul,add_zero]

/-- Conditional mean of a difference of unmarked estimators at
fixed outside seed count. There are n uncovered and r covered groups. -/
def countMean (a : ℝ) (n r : ℕ) (J : ℕ → ℕ → ℝ) : ℝ :=
  binomial a n fun h => binomial a r fun y => J (h+y) (r-y)

/-- The conditional means through coverage z and zero values at U=0
force the difference of count estimators to vanish at U=z. -/
theorem count_inversion (ha : 0 < a) (ha' : a < 1) (J : ℕ → ℕ → ℝ)
    (h₀ : ∀ x, J x 0 = 0) (z : ℕ)
    (he : ∀ r ≤ z, 0 < r → ∀ n, countMean a n r J = 0) (x : ℕ) : J x z = 0 := by
  induction z using Nat.strong_induction_on generalizing x with
  | ind z ih =>
    by_cases hz : z = 0
    · rw [hz,h₀]
    let F := fun h => binomial a z fun y => J (h+y) (z-y)
    have hF : ∀ n, binomial a n F = 0 := he z le_rfl (Nat.pos_of_ne_zero hz)
    have hf := triangular ha F (by simpa using hF 0) (fun n _ => hF n) x
    unfold F binomial at hf
    rw [sum_eq_single 0] at hf
    · simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.add_zero,
        Nat.sub_zero] at hf
      exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ (sub_pos.mpr ha').ne')
    · intro y _ hy
      have hlt : z-y < z := Nat.sub_lt (Nat.pos_of_ne_zero hz) (Nat.pos_of_ne_zero hy)
      dsimp only
      rw [ih (z-y) hlt (fun r hr => he r (hr.trans hlt.le)) (x+y),mul_zero,mul_zero]
    · simp

theorem marked_inversion (ha : 0 < a) (f : ℕ → ℝ) (z : ℕ)
    (he : ∀ n, binomial a n f = (z : ℝ) + n) (x : ℕ) :
    f x = z + x / a := by
  refine inverse_transform ha f (fun i => z + i / a) (by simpa using he 0) ?_ x
  intro n _
  rw [he, inverse_mean ha]

end SnowballReplay
