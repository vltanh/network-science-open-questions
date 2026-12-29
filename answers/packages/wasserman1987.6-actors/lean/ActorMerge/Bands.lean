module

public import ActorMerge.Tail

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ActorMerge

variable {V : Type}

/-- An upper tail is monotone for masses proportional to powers of the odds. See `lem:monotone`. -/
theorem monotone {X : Type} [Fintype X] (K : X → ℕ)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (k : ℕ) :
    (∑ x ∈ univ.filter (fun x => k ≤ K x), r ^ K x) * (∑ x, s ^ K x) ≤
      (∑ x ∈ univ.filter (fun x => k ≤ K x), s ^ K x) * (∑ x, r ^ K x) := by
  let A := univ.filter (fun x => k ≤ K x)
  let B := univ.filter (fun x => ¬ k ≤ K x)
  have parts (t : ℝ) : (∑ x, t ^ K x) = (∑ x ∈ A, t ^ K x) + (∑ x ∈ B, t ^ K x) :=
    (sum_filter_add_sum_filter_not univ (fun x => k ≤ K x) _).symm
  rw [parts s,parts r,mul_add,mul_add,mul_comm (∑ x ∈ A, s ^ K x)]
  apply add_le_add_right
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun y hy => ?_
  have hxy : K y ≤ K x := (not_le.mp (mem_filter.mp hy).2).le.trans (mem_filter.mp hx).2
  have hs := hr.trans_le hrs
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrs (K x - K y))
    (show 0 ≤ r ^ K y * s ^ K y from by positivity)
  rw [show K x = K y + (K x - K y) from (Nat.add_sub_of_le hxy).symm,pow_add,pow_add]
  linarith

/-- Tail acceptance excludes every rejected threshold on its respective side. See `lem:grid`. -/
theorem grid (L H : ℝ → ℝ) (x q : ℝ)
    (hl : Antitone L) (hh : Monotone H) (lo : q ≤ L x) (hi : q ≤ H x) :
    (∀ z, H z < q → z < x) ∧ (∀ z, L z < q → x < z) := by
  constructor
  · exact fun z hz => lt_of_not_ge fun h => hz.not_ge (hi.trans (hh h))
  exact fun z hz => lt_of_not_ge fun h => hz.not_ge (lo.trans (hl h))

/-- A feasible ray preserves each strict lower bound precisely for nonnegative slopes. See `lem:rays`. -/
theorem recession {I : Type} (x v t : I → ℝ) (h : Strip x t) :
    (∀ a : ℝ, 0 ≤ a → Strip (fun i => x i + a * v i) t) ↔ ∀ i, 0 ≤ v i := by
  constructor
  · intro hv i
    by_contra! hi
    let a := (x i - t i) / (- v i)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (h i).le) (by linarith)
    have he : a * (-v i) = x i - t i := div_mul_cancel₀ _ (by linarith)
    have hh : t i < x i + a * v i := hv a ha i
    linarith
  intro hv a ha i
  exact (h i).trans_le (le_add_of_nonneg_right (mul_nonneg ha (hv i)))

end ActorMerge
