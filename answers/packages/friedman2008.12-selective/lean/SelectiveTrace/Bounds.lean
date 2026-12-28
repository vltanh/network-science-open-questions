module

public import SelectiveTrace.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SelectiveTrace

/-- Keep joins when suppressing vertices of degree two. See `lem:template`. -/
theorem template (v e b m r : ℤ) (_hm : 1 ≤ m) (hb : b ≤ m)
    (hr : e-v = r) (hd : 3*(v-b)+b ≤ 2*e) :
    v ≤ 2*r+2*m ∧ e ≤ 3*r+2*m := by
  omega

/-- Bound a degree in the pruned visited graph. See `lem:degree`. -/
theorem branching (v e D r : ℤ) (hr : e-v = r)
    (hd : D + 2*(v-1) ≤ 2*e) : D-1 ≤ 2*r+1 := by
  omega

/-- Iterate a uniform bound for a selective window. See `lem:windows`. -/
theorem windows (F : ℕ → ℝ) (a C : ℝ) (s : ℕ) (hs : 0 < s) (ha : 0 ≤ a)
    (hi : ∀ k < s, F k ≤ C*a^k)
    (ht : ∀ k, F (s+k) ≤ a^s * F k) :
    ∀ k, F k ≤ C*a^k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k s with h|h
    · exact hi k h
    have h' := ih (k-s) (by omega)
    calc
      F k = F (s+(k-s)) := by rw [Nat.add_sub_of_le h]
      _ ≤ a^s * F (k-s) := ht _
      _ ≤ a^s * (C*a^(k-s)) := mul_le_mul_of_nonneg_left h' (pow_nonneg ha _)
      _ = C*a^k := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le h]

private theorem shiftedSeries (u : ℝ) (h : ℕ) (hp : 0 < u) (hl : u < 1) :
    Summable (fun l : ℕ => (l+1 : ℝ)^h * u^l) := by
  have hn : ‖u‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hp]
  have hS : Summable (fun l : ℕ => ((l+1:ℕ):ℝ)^h * u^(l+1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^h * u^n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one h hn)
  refine (hS.mul_right u⁻¹).congr ?_
  intro l
  change ((l+1:ℕ):ℝ)^h * u^(l+1) * u⁻¹ = (l+1 : ℝ)^h * u^l
  rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

/-- Sum the weight of the repeated chains. See `lem:tail`. -/
theorem geometricTail (q u : ℝ) (a p : ℕ) (hq : 0 < q) (hu : 0 < u) (ht : q*u^a < 1) :
    Summable (fun n : ℕ => (n+1:ℝ)^p * q^n * u^(a*n)) := by
  refine (shiftedSeries (q*u^a) p (by positivity) ht).congr ?_
  intro n
  rw [mul_pow, pow_mul, mul_assoc]

end SelectiveTrace
