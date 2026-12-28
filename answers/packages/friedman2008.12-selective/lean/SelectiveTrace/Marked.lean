module

public import SelectiveTrace.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SelectiveTrace

/-- Split the path count by the linear test. See `lem:coverage`. -/
theorem coverage {X : Type} [Fintype X] (P T : X → Prop)
    (h : ∀ x, T x → P x) :
    mass P = mass T + mass (fun x => P x ∧ ¬ T x) := by
  have cnt (U : X → Prop) : mass U = ∑ x, if U x then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [mass]
  rw [cnt, cnt, cnt, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases ht : T x
  · simp [ht, h x ht]
  · simp [ht]

/-- Expand a power without commuting the factors. See `lem:ordered`. -/
theorem orderedPower {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]
    (w : J → ℝ) (A : J → Matrix V V ℝ) (m : ℕ) :
    mix w A ^ m = ∑ h : Fin m → J, (∏ j, w (h j)) • blocks A h := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    rw [pow_succ', ih]
    conv_rhs =>
      rw [← (Fin.consEquiv (fun _ : Fin (m+1) => J)).sum_comp, Fintype.sum_prod_type]
    unfold mix
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [Fin.prod_univ_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [blocks, List.ofFn_succ, Fin.consEquiv]

/-- Recover the full test and the join failures separately. See `thm:joins`. -/
theorem joins {V J X : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype X]
    (w : J → ℝ) (A : J → Matrix V V ℝ) (m : ℕ)
    (P T : (Fin m → J) → X → Prop)
    (hp : ∀ h, (blocks A h).trace = mass (P h))
    (ht : ∀ h x, T h x → P h x) :
    (mix w A ^ m).trace = shifted w (fun h => mass (T h)) +
      shifted w (fun h => mass (fun x => P h x ∧ ¬ T h x)) := by
  rw [orderedPower, Matrix.trace_sum]
  unfold shifted
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, hp, coverage (P g) (T g) (ht g), mul_add]

end SelectiveTrace
