module

public import DyadScore.Profile

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScore

variable {V : Type} [Fintype V]

/-- An additive logistic example with a nonzero limiting bias. See `lem:types`. -/
theorem exampleTypes :
    let x : ℝ := 1/16
    let y : ℝ := 1/4
    let z : ℝ := 5/8
    x/(1-x) * (z/(1-z)) = (y/(1-y))^2 ∧
    contrast x y z = 3/2048 ∧ bias x y z = -(1/1344) ∧
    information x y z = 8577/524288 ∧
    (bias x y z)^2 / information x y z = 128/3782457 := by
  norm_num [contrast, scale, variance, information, bias]

/-- Replication with vanishing cross weights permits arbitrary noncentrality. See `lem:replication`. -/
theorem replication (B I K : ℝ) (hb : B ≠ 0) (hi : 0 < I) :
    ∃ k : ℕ, 0 < k ∧ K < B^2 / (I / k) := by
  have hb2 : 0 < B^2 := sq_pos_of_ne_zero hb
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (K * I / B^2))
  have hk0 : (0:ℝ) < k := (le_max_left _ _).trans_lt hk
  have h := (div_lt_iff₀ hb2).mp ((le_max_right _ _).trans_lt hk)
  refine ⟨k, by exact_mod_cast hk0, ?_⟩
  rw [div_div_eq_mul_div, lt_div_iff₀ hi]
  linarith

end DyadScore
