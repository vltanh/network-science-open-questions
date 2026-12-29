module

public import TreeSpheres.Spheres

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeSpheres



lemma short (p q : ℝ) (d i n : ℕ) (h : n < i) : ret p q d n i = 0 := by
  induction n generalizing i with
  | zero => rw [ret, ite_eq_right (by omega)]
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [ret, ih i (by omega), ih (i+2) (by omega)]
      simp

/-- A shortest inward path follows its unique inward edge. See `lem:first`. -/
theorem first (p q : ℝ) (d i n : ℕ) (h : n ≤ i) (hi : i < d ∨ d = 0) :
    ret p q d n i = if n = i then q^i else 0 := by
  rcases h.eq_or_lt with h|h
  · subst n
    rw [ite_eq_left rfl]
    induction i with
    | zero => simp [ret]
    | succ i ih =>
      rw [ret, ite_eq_right (by omega), short p q d (i+2) i (by omega),
        ih (by omega) le_rfl, pow_succ]
      ring
  · rw [ite_eq_right h.ne, short p q d i n h]

/-- Return probabilities agree before the boundary can affect a return. See `thm:agree`. -/
theorem agree (p q : ℝ) (d i n : ℕ) (hi : i ≤ d) (hn : n+i < 2*d) :
    ret p q d n i = ret p q 0 n i := by
  induction n generalizing i with
  | zero => simp [ret]
  | succ n ih =>
    cases i with
    | zero =>
      simp only [ret]
      exact ih 1 (by omega) (by omega)
    | succ i =>
      by_cases h : i+1 = d
      · rw [short p q d _ _ (by omega), short p q 0 _ _ (by omega)]
      · simp only [ret]
        rw [ ite_eq_right h, ite_eq_right (by omega),
          ih i (by omega) (by omega), ih (i+2) (by omega) (by omega)]

/-- First correction at a positive level. See `lem:front`. -/
theorem front (p q : ℝ) (hs : p+q = 1) (d i j : ℕ) (hi : 0 < i) (hd : i+j = d) :
    ret p q d (d+j) i - ret p q 0 (d+j) i = p^(j+1)*q^(d-1) := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [Nat.add_zero] at hd
      subst d
      rw [Nat.add_zero, ret, ite_eq_left rfl,
        first p q (i+1) i i le_rfl (by omega),
        first p q 0 (i+1) (i+1) le_rfl (by omega)]
      simp only [ite_true, Nat.add_sub_cancel, pow_succ]
      linear_combination -q^i*hs
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      have h := ih (i+2) (by omega) (by omega)
      rw [← Nat.add_assoc]
      simp only [ret]
      rw [ ite_eq_right (by omega), ite_eq_right (by omega),
        agree p q d i (d+j) (by omega) (by omega), pow_succ p (j+1)]
      linear_combination p*h

/-- Exact first correction to the root return probability. See `thm:sharp`. -/
theorem sharp (p q : ℝ) (hs : p+q = 1) (d : ℕ) (hd : 0 < d) :
    ret p q d (2*d) 0 - ret p q 0 (2*d) 0 = p^d*q^(d-1) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [show 2*(d+1) = d+1+d+1 by omega]
    simp only [ret]
    exact front p q hs (d+1) 1 d (by omega) (by omega)

end TreeSpheres
