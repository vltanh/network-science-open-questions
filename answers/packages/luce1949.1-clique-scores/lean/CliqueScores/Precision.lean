module

public import CliqueScores.Stability
public import CliqueScores.Sharp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace CliqueScores

variable {V : Type*} [Fintype V] [DecidableEq V] {S W : Matrix V V ℝ}
    {R η : ℝ} {f : Matrix V V ℝ → Matrix V V ℝ}

private lemma add_rounding {A B : Matrix V V ℝ} {e : ℝ}
    (hf : ∀ X, ‖f X - X‖ ≤ η) (hη : 0 ≤ η) (hR : 1 ≤ R)
    (he : η ≤ e) (hb : ‖A - B‖ ≤ R * (54 * e)) :
    ‖f A - B‖ ≤ R * (64 * e) := by
  have hh : η ≤ R * e :=
    he.trans (le_mul_of_one_le_left (hη.trans he) hR)
  calc
    _ = ‖f A - A + (A - B)‖ := by rw [sub_add_sub_cancel]
    _ ≤ η + R * (54 * e) := (norm_add_le _ _).trans (add_le_add (hf A) hb)
    _ ≤ _ := by linarith

/-- A uniform operator bound on the rounding map propagates through the updates. -/
theorem propagated [Nonempty V] (hs : Sᵀ = S) (hR : 1 ≤ R)
    (hr : ∀ i, ∑ j, |S i j| ≤ R) {d : ℕ} (he : Even d)
    (hf : ∀ X, ‖f X - X‖ ≤ η) (hη : 0 ≤ η) (k : ℕ) (hk : 64 ^ k * η ≤ 1) :
    ‖(run f (S ^ (d + 1)) d R k).1 - (run id (S ^ (d + 1)) d R k).1‖ ≤
      R * (64 ^ k * η) ∧
    ‖(run f (S ^ (d + 1)) d R k).2 - (run id (S ^ (d + 1)) d R k).2‖ ≤
      64 ^ k * η := by
  induction k with
  | zero =>
    rw [run, run, pow_zero, one_mul]
    exact ⟨(hf _).trans (le_mul_of_one_le_left hη hR), hf _⟩
  | succ k ih =>
    have ht : η ≤ 64 ^ k * η := le_mul_of_one_le_left hη (one_le_pow₀ (by norm_num))
    rw [pow_succ' (64 : ℝ), mul_assoc] at hk ⊢
    have hm : 64 ^ k * η ≤ 1 := by linarith
    have hpos : 0 < R := zero_lt_one.trans_le hR
    have hb := state_bounds hs hpos hr he k
    have hz := update_bound (Nat.succ_ne_zero d) hpos.le (hη.trans ht) hm
      hb.1 hb.2 (ih hm).1 (ih hm).2
    rw [run, run]
    constructor
    · exact add_rounding hf hη hR ht hz.1
    · have ha := add_rounding hf hη (le_refl (1 : ℝ)) ht
        (hz.2.trans (one_mul _).symm.le)
      rwa [one_mul] at ha

private lemma grid_size (q d : ℕ) :
    4 * (q : ℝ) ^ 3 * (64 : ℝ) ^ rounds q d < denominator q d := by
  have h : 4 * (q : ℝ) ^ 3 < 2 ^ (Nat.log 2 (4 * q ^ 3) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (4 * q ^ 3)
  unfold denominator
  rw [Nat.add_assoc, pow_add, pow_mul]
  push_cast
  rw [mul_comm (4 * (q : ℝ) ^ 3)]
  exact mul_lt_mul_of_pos_left h (by positivity)

private lemma precision_budget {q : ℕ} (hq : q ≠ 0) (d : ℕ) :
    (64 : ℝ) ^ rounds q d * ((q : ℝ) * (denominator q d : ℝ)⁻¹) ≤
      (4 * (q : ℝ) ^ 2)⁻¹ := by
  have hD : 0 < (denominator q d : ℝ) := by unfold denominator; positivity
  have hp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  field_simp
  linarith [grid_size q d]

/-- Dyadic evaluation has total score error at most three quarters. -/
theorem finite_accuracy (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    |score (finiteMatrix (S ^ (d + 1)) d) C - score S C| ≤ 3 / 4 := by
  cases isEmpty_or_nonempty V with
  | inl hi => norm_num [score, Subsingleton.elim C ∅]
  | inr hi =>
    let q := Fintype.card V
    let D := (denominator q d : ℝ)
    have hq : q ≠ 0 := Fintype.card_pos.ne'
    have hR : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hR' : 0 < (q : ℝ) := zero_lt_one.trans_le hR
    have hD : 0 < D := by unfold D denominator; positivity
    have hr : ∀ i, ∑ j, |S i j| ≤ (q : ℝ) := by
      intro i
      calc
        _ ≤ ∑ _j : V, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rcases hS.2.2 i j with e|e <;> simp [e]
        _ = _ := by simp [q]
    have hb := precision_budget hq d
    have ht : (4 * (q : ℝ) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith)
    have hm := (propagated hS.1 hR hr he (fun A => grid_bound A hD)
      (by positivity) (rounds q d) (hb.trans ht)).1
    let P := finiteMatrix (S ^ (d + 1)) d
    let A := filterMatrix (S ^ (d + 1)) d
    have hu : ‖P - A‖ ≤ (q : ℝ) * (4 * (q : ℝ) ^ 2)⁻¹ :=
      hm.trans (mul_le_mul_of_nonneg_left hb hR'.le)
    have hc : (C.card : ℝ) ≤ q := by exact_mod_cast Finset.card_le_univ C
    have hw : |score P C - score A C| ≤ 1 / 4 := by
      rw [show score P C - score A C = score (P - A) C by
        simp [score, Finset.sum_sub_distrib]]
      refine (block_bound _ _).trans ?_
      exact (mul_le_mul hu hc (by positivity) (by positivity)).trans (by field_simp; norm_num)
    refine (abs_sub_le (score P C) (score A C) (score S C)).trans ?_
    exact (add_le_add hw (score_accuracy hS he C)).trans (by norm_num)

theorem finite_from_power (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    Selects (finiteMatrix (S ^ (d + 1)) d) C ↔ Clique S C :=
  selector hS (fun D => lt_of_le_of_lt (finite_accuracy hS he D) (by norm_num)) C

theorem finite_from_measurements (hS : Mutual S) {d : ℕ} (he : Even d)
    (h : ∀ i j, |W i j - (S ^ (d + 1)) i j| < 1 / 2) (C : Finset V) :
    Selects (finiteMatrix (rounded W) d) C ↔ Clique S C := by
  rw [round_power hS h]
  exact finite_from_power hS he C

end CliqueScores
