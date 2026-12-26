module

public import NetAccuracy.Population
public import NetAccuracy.Birthday
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Occupancy noise accumulates at most one unit of second moment per draw. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m : ℕ} [NeZero n]

private lemma transition (k : ℕ) (hk : k ≤ n) (H : ℕ → ℝ) :
    (𝔼 u : Fin (n*(n+1)), H (step (large n) k u.val)) =
    H k + ((n : ℝ)-k)/(n+1) * (H (k+1) - H k) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : (n : ℝ) + 1 ≠ 0 := by linarith
  have hg : large n k ≤ n*(n+1) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ _)
  rw [Fintype.expect_eq_sum_div_card, step_sum _ _ hg]
  simp only [large, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

omit [NeZero n] in
private lemma slope (j k : ℕ) :
    (k : ℝ) + ((n : ℝ)-k)/(n+1) - occupancy n (j+1) =
      avoid n * ((k : ℝ) - occupancy n j) := by
  have hp : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold occupancy
  rw [pow_succ]
  unfold avoid
  field_simp
  ring

private lemma noise (k j : ℕ) (hk : k ≤ n) :
    (𝔼 u : Fin (n*(n+1)), ((step (large n) k u.val : ℝ) - occupancy n (j+1))^2) ≤
      ((k : ℝ) - occupancy n j)^2 + 1 := by
  let p := ((n : ℝ)-k)/(n+1)
  have hp : p ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < n+1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [transition k hk (fun i => ((i : ℝ) - occupancy n (j+1))^2)]
  rw [Nat.cast_add, Nat.cast_one]
  have he : ((k : ℝ) - occupancy n (j+1))^2 +
      p * (((k : ℝ)+1 - occupancy n (j+1))^2 - ((k : ℝ) - occupancy n (j+1))^2) =
      (avoid n * ((k : ℝ) - occupancy n j))^2 + p - p^2 := by
    rw [← slope]
    unfold p
    ring
  have hv : avoid n ^ 2 ≤ 1 := pow_le_one₀ avoid_pos.le (avoid_lt_one _).le
  rw [he, mul_pow]
  linarith [mul_le_of_le_one_left (sq_nonneg ((k : ℝ) - occupancy n j)) hv, sq_nonneg p]

/-- The expected squared deviation from mean occupancy is at most the number
of draws. -/
theorem occupancy_moment (m j : ℕ) (hj : j ≤ m) :
    (𝔼 w : Tape n m, ((visits (large n) w j : ℝ) - occupancy n j)^2) ≤ j := by
  induction j with
  | zero => simp [visits, occupancy]
  | succ j ih =>
    have hH : LocalAt (j+1) (fun x => ((x (j+1) : ℝ) - occupancy n (j+1))^2) := by
      intro x y h
      simp only [h _ le_rfl]
    rw [one_ticket (large n) hj hH]
    have h := expect_le_expect (s := univ) (fun (w : Tape n m) _ =>
      noise _ j (visits_le (g := large n) w (by simp [large]) j))
    simp only [next, Function.update_self]
    refine h.trans ?_
    rw [expect_add_distrib, Fintype.expect_const, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (ih (by omega)) _

end NetAccuracy
