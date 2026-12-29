module

public import RatioOrbit.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RatioOrbit



/-- A strict scalar test detects preservation on the whole ray. See `lem:scalar`. -/
theorem scalar (u r : ℝ) (hu : 0 < u) (hr : 0 ≤ r*u) :
    ∀ z : ℝ, 0 ≤ z → 0 ≤ r*z := by
  intro z hz
  exact mul_nonneg (nonneg_of_mul_nonneg_left hr hu) hz

/-- The orbit satisfies a recurrence determined by the trace and determinant. See `lem:recurrence`. -/
theorem recurrence (a b c d : ℝ) (n : ℕ) :
    orbit a b c d (n+2) =
      ((a+d)*(orbit a b c d (n+1)).1 + (b*c-a*d)*(orbit a b c d n).1,
       (a+d)*(orbit a b c d (n+1)).2 + (b*c-a*d)*(orbit a b c d n).2) := by
  rw [orbit, orbit]
  apply Prod.ext <;> simp only [act] <;> ring

lemma drop (a b c d u v : ℝ) (hd : 0 < d) (ha : a ≤ d)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 < v) (hu' : 0 ≤ a*u+b*v) :
    d*(a*u+b*v)/(c*u+d*v) ≤ d*u/v + b := by
  calc
    _ ≤ d*(a*u+b*v)/(d*v) := by
        apply div_le_div_of_nonneg_left (mul_nonneg hd.le hu') (mul_pos hd hv)
        exact le_add_of_nonneg_left (mul_nonneg hc hu)
    _ = (a*u+b*v)/v := by field_simp
    _ ≤ d*u/v + b := by
        rw [div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne']
        exact add_le_add_left (mul_le_mul_of_nonneg_right ha hu) _

/-- With the wrong sign the endpoint orbit cannot remain in the closed quadrant. See `lem:escape`. -/
theorem escape (a b c d : ℝ) (ha : 0 ≤ a) (hb : b < 0) (hc : 0 < c)
    (hd : a < d) : ¬ weakAll a b c d := by
  intro hw
  have hd' : 0 < d := ha.trans_lt hd
  have hv (n : ℕ) : 0 < (orbit a b c d (n+1)).2 := by
    induction n with
    | zero => simpa [orbit, act] using hc
    | succ n ih =>
      rw [orbit]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hw (n+1)).1) (mul_pos hd' ih)
  let R := fun n : ℕ => d*(orbit a b c d (n+1)).1/(orbit a b c d (n+1)).2
  have hstep (n : ℕ) : R (n+1) ≤ R n + b :=
    drop a b c d _ _ hd' hd.le hc.le (hw (n+1)).1 (hv n) (hw (n+2)).1
  have hbound (n : ℕ) : R n ≤ R 0 + n*b := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith [hstep n]
  obtain ⟨n, hn⟩ := exists_nat_gt (R 0 / (-b))
  rw [div_lt_iff₀ (by linarith : 0 < -b)] at hn
  have hnn : 0 ≤ R n := div_nonneg (mul_nonneg hd'.le (hw (n+1)).1) (hv n).le
  linarith [hbound n]

end RatioOrbit
