module

public import CriticalSlope.Shifts

public section

open Real

namespace CriticalSlope


/-- A crossing witnessed by disjoint arms, followed by an occupied circuit
gluing bound, compares probabilities at a short and a long distance. -/
theorem arm_scale {s n K p q B : ℝ}
    (hs : 0 < s) (hn : 0 ≤ n) (hk : 0 ≤ K) (hp : 0 ≤ p) (hb : 0 ≤ B)
    (cover : s ≤ n * (K * B)^2) (glue : p * B ≤ K * q) :
    p ≤ K^2 * q * n^(1/2:ℝ) * s^(-1/2:ℝ) := by
  rw [show (-1/2:ℝ) = -(1/2) by ring, Real.rpow_neg hs.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.2 hs)]
  have cmp := Real.sqrt_le_sqrt cover
  rw [Real.sqrt_mul hn, Real.sqrt_sq (mul_nonneg hk hb)] at cmp
  calc
    _ ≤ p * (√n * (K * B)) := mul_le_mul_of_nonneg_left cmp hp
    _ = K * √n * (p * B) := by ring
    _ ≤ K * √n * (K * q) := mul_le_mul_of_nonneg_left glue (by positivity)
    _ = _ := by ring

/-- An occupied arm and a vacant arm are respectively increasing and
decreasing. The last hypothesis is their negative correlation bound. -/
theorem query_cost {s n K p q B v w a : ℝ}
    (hs : 0 < s) (hn : 0 ≤ n) (hk : 0 ≤ K) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hb : 0 ≤ B) (hv : 0 ≤ v) (cover : s ≤ n * (K * B)^2)
    (glue : p * B ≤ K * q) (vacant : v ≤ K * s^(-a)) (query : w ≤ p * v) :
    w ≤ K^3 * q * n^(1/2:ℝ) * s^(-1/2-a) := by
  apply query.trans
  have m := mul_le_mul (arm_scale hs hn hk hp hb cover glue) vacant hv (by positivity)
  refine m.trans_eq ?_
  rw [sub_eq_add_neg (-1/2:ℝ), Real.rpow_add hs]
  ring

open MeasureTheory

/-- The derivative expense of a crossing with nondegenerate variance. -/
theorem crossing_cost {I A : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    {E : Set (I → A)} {T n : ℕ} [NeZero n]
    (ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    (Q : Fin n → Plan E T) {v D a R H : ℝ}
    (ha : 0 < a) (ha' : a < 1/2) (hr : 0 ≤ R)
    (shift : I → Fin 4 → Equiv.Perm (Fin n))
    (point : ∀ i j, ∃ u, (Measure.pi ν).real ((Q j).queried i) ≤ R * (n:ℝ)^(1/2:ℝ) *
      (((shift i u j).val:ℝ)+1)^(-1/2-a))
    (variance : v ≤ (Measure.pi ν).real E * (1 - (Measure.pi ν).real E))
    (russo : ∑ i, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops E i) ≤ H * D) :
    v ≤ 4 * R / (1/2-a) * (n:ℝ)^(-a) * (H * D) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  apply variance.trans
  have budget (i) := shift_bound hn ha ha' hr (shift i) (point i)
  have h := average_bound ν Q (ρ := 4 * R / (1/2-a) * (n:ℝ)^(-a))
    (by simpa only [Fintype.card_fin] using budget)
  have : 0 < (1/2:ℝ)-a := sub_pos.mpr ha'
  exact h.trans (mul_le_mul_of_nonneg_left russo (by positivity))

end CriticalSlope
