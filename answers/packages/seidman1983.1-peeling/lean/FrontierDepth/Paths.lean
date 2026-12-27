module

public import FrontierDepth.Attainment
public import FrontierDepth.Line
public import FrontierDepth.Pieces

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FrontierDepth

variable {A V : Type} [Fintype A] [Fintype V] {H : SimpleGraph A} {G : SimpleGraph V}
  {s : A → ℕ} {k t : ℕ} {b : Bool} {f : A → V}

variable {q : ℕ}

private lemma full_start (h : k ≤ q + 1 ∨ (0 < t ∧ k ≤ q + 2)) :
    start (line t) (fun _ ↦ q) k b = univ := by
  unfold start
  split
  · rfl
  · exact line_full t (by omega)

private lemma slow_path (ht : 0 < t) (e : q + 2 = k)
    (w : weighted (line t) (fun _ ↦ q) k = ∅) :
    duration (line t) (fun _ ↦ q) k b = t / 2 + 1 := by
  have z : start (line t) (fun _ ↦ q) k b = univ := full_start (by omega)
  apply duration_eq
  intro j
  rw [survivors,z,w,eq_empty_iff_forall_notMem]
  constructor
  · intro f
    by_contra! h
    exact f ⟨j,by omega⟩ ((interval e.symm j _).mpr (by simp; omega))
  · intro h i hi
    have := (interval e.symm j i).mp hi
    omega

private lemma one_round (w : weighted H s k = ∅) (ne : (start H s k b).Nonempty)
    (small : ∀ x, s x + count H univ x < k) : duration H s k b = 1 := by
  apply le_antisymm
  · apply duration_le
    rw [w]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have : k ≤ s x + count H (start H s k b) x := (mem_step.mp hx).2
    have := count_mono H x (subset_univ (start H s k b))
    have := small x
    omega
  · by_contra! h
    have z : duration H s k b = 0 := by omega
    have bad := stabilizes H s k b
    rw [z,w] at bad
    exact ne.ne_empty bad

private lemma fast_path (lt : q < k) (long : 0 < t → q + 1 < k)
    (e : ¬(q + 2 = k ∧ 0 < t)) (w : weighted (line t) (fun _ ↦ q) k = ∅) :
    duration (line t) (fun _ ↦ q) k b = pathValue k q t b := by
  have small (x : Fin (t + 1)) : q + count (line t) univ x < k := by
    have := line_degree univ x
    omega
  unfold pathValue
  split
  · apply one_round w _ small
    rw [full_start (by omega)]
    exact line_nonempty t
  · cases b
    · have h : start (line t) (fun _ ↦ q) k false = ∅ :=
        line_empty (by omega) (by omega)
      apply Nat.eq_zero_of_le_zero
      apply duration_le
      exact h.trans w.symm
    · exact one_round w (line_nonempty t) small

/-- A contact demand meeting the target alone, or with one path neighbor on
    a positive-length path, rules out an occurrence. `lem:impossible` -/
theorem pathImpossible (k q t : ℕ) (b : Bool)
    (G : SimpleGraph V) (f : Fin (t + 1) → V)
    (h : k ≤ q ∨ (0 < t ∧ k ≤ q + 1)) : ¬ Occurs (line t) (fun _ ↦ q) k b G f := by
  intro o
  exact (line_nonempty t).ne_empty ((line_full t h).symm.trans (comparison o).1)

/-- Exact minimum for a path with a uniform positive lower bound on its
    number of core neighbors, including length zero. `thm:path` -/
theorem pathOptimum (k q t : ℕ) (b : Bool) (hq : 0 < q)
    (feasible : q < k) (long : 0 < t → q + 1 < k) :
    Sharp (line t) (fun _ ↦ q) k b (pathValue k q t b) := by
  have w := line_empty feasible long
  have h := optimum (line t) (fun _ ↦ q) k b (fun _ ↦ hq) w
  by_cases u : q + 2 = k ∧ 0 < t
  · rw [slow_path u.2 u.1 w] at h
    simpa [pathValue,u.1,u.2,show q + 1 ≠ k by omega] using h
  · rw [fast_path feasible long u w] at h
    exact h

/-- The sharp higher-core answer is zero in the full frontier and one
    when the path lies in the previous core. `cor:higher` -/
theorem higher (k t : ℕ) (b : Bool) (hk : 4 ≤ k) :
    Sharp (line t) (fun _ ↦ 1) k b (if b then 1 else 0) := by
  have h := pathOptimum k 1 t b (by omega) (by omega) (by omega)
  rw [pathValue,ite_eq_right (by omega),ite_eq_right (by omega)] at h
  exact h

/-- With k-2 guaranteed target-core neighbors, path length forces the
    optimal half-length bound. `cor:supported` -/
theorem supported (k t : ℕ) (b : Bool) (hk : 3 ≤ k) (ht : 0 < t) :
    Sharp (line t) (fun _ ↦ k - 2) k b (t / 2 + 1) := by
  have h := pathOptimum k (k - 2) t b (by omega) (by omega) (by omega)
  rw [pathValue,ite_eq_right (by omega),ite_eq_left (by omega)] at h
  exact h

end FrontierDepth
