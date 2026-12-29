module

public import TraceSums.Cost

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TraceSums

variable {V : Type}

/-- A polynomial converging to a constant on integer squares. See `lem:square`. -/
theorem squareTest (P : Polynomial ℝ) (a : ℝ)
    (h : Filter.Tendsto (fun m : ℕ => P.eval ((m:ℝ)^2) - a)
      Filter.atTop (nhds 0)) : P = Polynomial.C a := by
  have ht : Filter.Tendsto (fun m : ℕ => P.eval ((m:ℝ)^2)) Filter.atTop (nhds a) := by
    simpa using h.add_const a
  have hs : Filter.Tendsto (fun m : ℕ => (m:ℝ)^2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hd : P.degree ≤ 0 := by
    by_contra! hp
    exact not_tendsto_nhds_of_tendsto_atTop ((Polynomial.abs_tendsto_atTop hp).comp hs)
      |a| ht.abs
  have he := Polynomial.eq_C_of_degree_le_zero hd
  have hq : P.coeff 0 = a := by
    apply tendsto_nhds_unique _ ht
    conv => arg 1; ext m; rw [he, Polynomial.eval_C]
    exact tendsto_const_nhds
  exact he.trans (congrArg Polynomial.C hq)

/-- Recovery from the scaled discrepancies at every order. See `thm:identify`. -/
theorem identify (S : ℕ → Polynomial ℝ) (c : ℝ)
    (h : ∀ r, Filter.Tendsto (sample S c r) Filter.atTop (nhds 0)) (i : ℕ) :
    S i = Polynomial.C (if i = 0 then c else 0) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply squareTest
    have hs : sample S c i = fun m : ℕ =>
        (S i).eval ((m:ℝ)^2) - if i = 0 then c else 0 := by
      funext m
      rw [sample, sum_range_succ]
      have hz : ∑ j ∈ range i, ((2:ℝ)^m)^(i-j) *
          ((S j).eval ((m:ℝ)^2) - if j = 0 then c else 0) = 0 := by
        apply sum_eq_zero
        intro j hj
        rw [ih j (mem_range.mp hj), Polynomial.eval_C, sub_self, mul_zero]
      simp [hz]
    rw [← hs]
    exact h i

/-- Values in return probability normalization. See `cor:normalize`. -/
theorem normalize (S : ℕ → Polynomial ℝ) (q : ℝ) (hq : 0 < q)
    (h : ∀ r, Filter.Tendsto (sample S ((q+1)/q) r) Filter.atTop (nhds 0))
    (i : ℕ) :
    Polynomial.C (q/(q+1)) * S i = if i = 0 then 1 else 0 := by
  rw [identify S _ h i]
  split
  · rw [← map_mul]
    have hq' : 0 < q+1 := by linarith
    rw [show q/(q+1)*((q+1)/q)=1 by field_simp, map_one]
  · simp

end TraceSums
