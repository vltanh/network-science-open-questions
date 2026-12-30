module

public import MayerRatios.FrontCapLog

@[expose] public section

namespace MayerRatios.Front.Cap

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {c : ℕ → ℝ} {a u : ℝ}

variable {H : ℝ} {k : ℕ}

/-- Cost of the removed factors for a fixed Taylor section. -/
def factorCost (N : ℕ) := ∑ j ∈ range (N+1), (5/4:ℝ)^j

lemma cost_pos (N : ℕ) : 0 < factorCost N := by
  unfold factorCost
  rw [sum_range_succ]
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => by positivity) (by positivity)

lemma point_bound (ha : 0 ≤ a) (hu : 0 < u) (hH : 0 < H)
    (hs : Summable (fun n => |c n| * (a+u)^n))
    (hb : ∑' n, |c n| * (a+u)^n ≤ H)
    (hk : ∀ n : ℕ, |signed c a (n+2)| ≤
      6*H / (3*u/2)^(n+2) + k / u^(n+2)) (j : ℕ) :
    shifted c a j * (5*u/4)^j ≤ 6*H*(5/6)^j + k*(5/4)^j := by
  have h₁ := (shift_small ha hu hs j).trans hb
  rcases j with _ | (_ | n)
  · norm_num at h₁ ⊢
    linarith
  · norm_num at h₁ ⊢
    linarith
  have hx := hk n
  rw [signed_abs ha (by omega)] at hx
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (5*u/4)^(n+2))).trans_eq ?_
  have he (x y t : ℝ) (m : ℕ) : x/y^m*t^m = x*(t/y)^m := by
    rw [div_pow]
    ring
  have h₂ : 5*u/4 / (3*u/2) = 5/6 := by field_simp; ring
  have h₃ : 5*u/4 / u = 5/4 := by field_simp
  rw [add_mul, he, he, h₂, h₃]

lemma partial_bound (ha : 0 ≤ a) (hu : 0 < u) (hH : 0 < H)
    (hs : Summable (fun n => |c n| * (a+u)^n))
    (hb : ∑' n, |c n| * (a+u)^n ≤ H)
    (hk : ∀ n : ℕ, |signed c a (n+2)| ≤
      6*H / (3*u/2)^(n+2) + k / u^(n+2)) (N : ℕ) :
    ∑ n ∈ range (N+1), |c n| * (a+5*u/4)^n ≤ 36*H + k*factorCost N := by
  have hp : 0 ≤ (5/6:ℝ) := by norm_num
  have hq : (5/6:ℝ) < 1 := by norm_num
  have h := (summable_geometric_of_lt_one hp hq).sum_le_tsum (range (N+1))
    (fun i _ => pow_nonneg hp i)
  rw [tsum_geometric_of_lt_one hp hq, show (1-(5/6:ℝ))⁻¹ = 6 by norm_num] at h
  refine (shift_partial ha hu hs (t := 5*u/4) (by positivity) N).trans ?_
  refine (sum_le_sum (s := range (N+1))
    (fun i _ => point_bound ha hu hH hs hb hk i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, factorCost]
  exact add_le_add_left ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6*H)).trans_eq
    (by ring)) _

end
end MayerRatios.Front.Cap
