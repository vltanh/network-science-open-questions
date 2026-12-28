module

public import WalkTypes.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace WalkTypes

/-- A geometric envelope sums the type errors and the tail of the principal series. See `lem:slices`. -/
theorem slices (k : ℕ) (u v : ℕ → ℝ) (C z : ℝ)
    (hc : 0 ≤ C) (hz : 0 < z) (hz' : z < 1)
    (h0 : ∀ m, k < m → u m = 0)
    (h : ∀ m, |u m - v m| ≤ C * z^(2 * max k m)) :
    Summable v ∧ |∑ m ∈ range (k+1), u m - ∑' m, v m| ≤ C * z^k / (1-z) := by
  have hout : ∀ m ∉ range (k+1), u m = 0 := by
    intro m hm
    rw [mem_range] at hm
    exact h0 m (by omega)
  have hu : Summable u := summable_of_ne_finset_zero hout
  have hg := summable_geometric_of_lt_one hz.le hz'
  have hG := hg.mul_left (C * z^k)
  have hd (m : ℕ) : ‖u m - v m‖ ≤ C * z^k * z^m := by
    rw [Real.norm_eq_abs, mul_assoc, ← pow_add]
    exact (h m).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz.le hz'.le (by omega)) hc)
  have he : Summable (fun m => u m - v m) := Summable.of_norm_bounded hG hd
  have hv : Summable v := by
    simpa using hu.sub he
  refine ⟨hv, ?_⟩
  have hu' : ∑' m, u m = ∑ m ∈ range (k+1), u m := tsum_eq_sum hout
  rw [← hu', ← hu.tsum_sub hv, ← Real.norm_eq_abs]
  have hd' : Summable (fun m => ‖u m - v m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd hG
  refine (norm_tsum_le_tsum_norm hd').trans ?_
  refine (hd'.tsum_le_tsum hd hG).trans_eq ?_
  rw [hg.tsum_mul_left, tsum_geometric_of_lt_one hz.le hz', div_eq_mul_inv]

/-- The radial transition on a regular tree contracts a geometric moment. See `lem:moment`. -/
theorem moment (p : ℕ → ℕ → ℝ) (q z : ℝ)
    (hp : ∀ t k, 0 ≤ p t k) (h0 : p 0 0 = 1)
    (hr : ∀ t f, avg p (t+1) f = avg p t (radial q f))
    (hq : 1 < q) (hz : 0 < z) (hz' : z < 1) (hx : 1 < q*z) :
    0 ≤ rate q z ∧ rate q z < 1 ∧ ∀ t, avg p t (fun k => z^k) ≤ rate q z ^ t := by
  have hq0 : 0 < q := by linarith
  have hpos : 0 ≤ rate q z := by unfold rate; positivity
  have hlt : rate q z < 1 := by
    unfold rate
    field_simp
    nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hz')]
  refine ⟨hpos, hlt, ?_⟩
  let f := fun k : ℕ => z^k
  have hs : ∀ k, radial q f k ≤ rate q z * f k := by
    intro k
    cases k with
    | zero =>
      simp [radial, f, rate]
      field_simp
      nlinarith [mul_pos (sub_pos.mpr hz') (show 0 < 1+z by positivity)]
    | succ k =>
      simp [radial, rate, f, pow_succ]
      apply le_of_eq
      field_simp
  intro t
  induction t with
  | zero => simp [avg, h0]
  | succ t ih =>
    rw [hr, pow_succ']
    refine le_trans (b := rate q z * avg p t f) ?_ (mul_le_mul_of_nonneg_left ih hpos)
    unfold avg
    rw [mul_sum]
    exact sum_le_sum fun k _ => by
      rw [mul_left_comm (rate q z)]
      exact mul_le_mul_of_nonneg_left (hs k) (hp t k)

end WalkTypes
