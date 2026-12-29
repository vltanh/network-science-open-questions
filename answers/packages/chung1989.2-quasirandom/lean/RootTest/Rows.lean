module

public import RootTest.Transfer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RootTest

variable {V : Type}

private theorem anti {r s : ℕ} {x y u v : ℝ} (hr : 0 < r)
    (hx : 0 < x) (hu : 0 < u) (hv : 0 < v)
    (he : x^r*u^s = y^r*v^s) (h : x < y) : v < u := by
  by_contra! hn
  exact ne_of_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (pow_lt_pow_left₀ h hx.le hr.ne') (pow_le_pow_left₀ hu.le hn s)
      (by positivity) (pow_pos (by linarith) _)) he

private theorem antiProduct {r s : ℕ} {x y u v : ℝ} (hs : 0 < s) (hr : s ≤ r)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (_hv : 0 < v)
    (he : x^r*u^s = y^r*v^s) (h : x < y) : y*v ≤ x*u := by
  have he' : (x*u)^s*x^(r-s) = (y*v)^s*y^(r-s) := by
    rw [mul_pow, mul_pow, mul_right_comm (x^s), mul_right_comm (y^s),
      ← pow_add, ← pow_add, Nat.add_sub_of_le hr, he]
  by_contra! hn
  refine ne_of_lt ?_ he'
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (pow_lt_pow_left₀ hn (by positivity) hs.ne') (pow_le_pow_left₀ hx.le h.le (r-s))
    (by positivity) (pow_pos hy _)

/-- Equal power scores reverse the order of the second factors. See `lem:monotone`. -/
theorem monotoneScores (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (x y u v : ℝ) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (he : x^r*u^s = y^r*v^s) :
    (x-y)*(u-v) ≤ 0 ∧ ((x-y)*(u-v) = 0 → x=y) ∧
      (s ≤ r → (x*u-y*v)*(Real.log x - Real.log y) ≤ 0) := by
  rcases lt_trichotomy x y with h|h|h
  · have h' := anti hr hx hu hv he h
    have hz := mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr h')
    refine ⟨hz.le, fun e => (hz.ne e).elim, fun hs' => ?_⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (antiProduct hs hs' hx hy hu hv he h))
      (sub_nonpos.mpr (Real.log_lt_log hx h).le)
  · simp [h]
  · have h' := anti hr hy hv hu he.symm h
    have hz := mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr h')
    refine ⟨hz.le, fun e => (hz.ne e).elim, fun hs' => ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (antiProduct hs hs' hy hx hv hu he.symm h))
      (sub_nonneg.mpr (Real.log_lt_log hy h).le)

/-- A nonnegative difference pairing gives uniqueness of positive rows. See `thm:positive`. -/
theorem positiveRows (V : Type) [Fintype V] (P : V → V → ℝ) (x y : V → ℝ)
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hu : ∀ i, 0 < act P x i) (hv : ∀ i, 0 < act P y i)
    (he : equalScores P x y r s)
    (hp : 0 ≤ ∑ i, (x i - y i) * (act P x i - act P y i)) : x = y := by
  have h i := monotoneScores r s hr hs _ _ _ _ (hx i) (hy i) (hu i) (hv i) (he i)
  have hn := fun i (_ : i ∈ (univ : Finset V)) => (h i).1
  have hz := (sum_eq_zero_iff_of_nonpos hn).mp ((sum_nonpos hn).antisymm hp)
  exact funext fun i => (h i).2.1 (hz i (mem_univ _))

end RootTest
