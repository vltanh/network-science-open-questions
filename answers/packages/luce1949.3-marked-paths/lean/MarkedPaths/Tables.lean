module

public import MarkedPaths.Paths

public section

namespace MarkedPaths

variable {V A : Type*} [Ring A] [DecidableEq V] [Fintype V] (X : Matrix V V A)
  (H : ℕ → Matrix V V A)

private lemma read_cell {N t : ℕ} {T : Finset V → Matrix V V A}
    (cells : ∀ (S : Finset V) (i j : V), S.card + t ≤ N → i ∉ S → j ∉ S →
      T S i j = paths X t S i j)
    (S : Finset V) (i j : V) (hs : S.card + t ≤ N) :
    lookup T S i j = paths X t S i j := by
  rw [← drop_ends X t S i j]
  apply cells
  · exact (Nat.add_le_add_right (Finset.card_erase_le.trans Finset.card_erase_le) t).trans hs
  · simp
  · simp

private lemma table_cell (N t : ℕ)
    (hist : ∀ k ≤ t, H k = redundant X k)
    (S : Finset V) (i j : V) (hs : S.card + t ≤ N) (hi : i ∉ S) (hj : j ∉ S) :
    table X H N t S i j = paths X t S i j := by
  induction t generalizing S i j with
  | zero =>
    by_cases he : S = ∅
    · subst S
      simp [table, paths, term, finish, weight, Matrix.one_apply]
    · have hn : S ≠ {i} := by
        intro h
        simp [h] at hi
      simp [table, paths, term, he, hn]
  | succ t ih =>
    by_cases he : S = ∅
    · subst S
      simp [table, advance, hist (t + 1) le_rfl, complement]
    by_cases hc : S.card ≤ t
    · simp only [table, advance, he, hc, hs, and_self, ite_false, ite_true, Matrix.of_apply]
      by_cases hij : i = j
      · subst j
        simp [paths_diag]
      rw [ite_eq_right (by simp [hij, hi, hj]), left_step,
        Finset.erase_eq_of_notMem hi, Matrix.mul_apply]
      have prev := ih (fun k hk => hist k (Nat.le_succ_of_le hk))
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.sub_apply, read_cell X prev S u j (by omega),
        read_cell X prev (insert i S) u j (by have := Finset.card_insert_le i S; omega)]
    · simp [table, advance, he, hc, overfull X t S i j hi hj (Nat.lt_of_not_ge hc)]

/-- Reconstruction from the history on the original matrix. -/
theorem lookup_correct (N t : ℕ) (hist : ∀ k ≤ t, H k = redundant X k)
    (S : Finset V) (i j : V) (hs : S.card + t ≤ N) :
    lookup (table X H N t) S i j = paths X t S i j :=
  read_cell X (table_cell X H N t hist) S i j hs

/-- A nonempty mask can contribute only below the half-length bound. -/
theorem mask_bound (N t : ℕ) (S : Finset V) (h : (N - 1) / 2 < S.card) :
    table X H N t S = 0 := by
  have he : S ≠ ∅ := by
    intro h0
    simp [h0] at h
  cases t with
  | zero => simp [table, he]
  | succ t =>
    have hc : ¬(S.card ≤ t ∧ S.card + (t + 1) ≤ N) := by omega
    simp only [table, advance, he, hc, ite_false]

/-- A recurrence using only the supplied matrices of smaller length. -/
theorem prediction (n : ℕ) (hist : ∀ k ≤ n, H k = redundant X k) :
    redundant X (n + 1) = predict X H n := by
  ext i j
  rw [one_sided, predict, assemble, Matrix.add_apply, Matrix.of_apply, hist n le_rfl,
    Matrix.mul_apply (M := X) (N := paths X n {i})]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun u _ => ?_)
  rw [lookup_correct X H (n + 1) n hist {i} u j (by simp [Nat.add_comm])]

/-- The double repetition term needs no history beyond the interior length. -/
theorem correction_eq (t : ℕ) (hist : ∀ k ≤ t, H k = redundant X k) :
    correction X H t = double X t := by
  ext i j
  have h : Matrix.of (lookup (table X H (t + 2) t) {i, j}) = paths X t {i, j} := by
    ext u v
    apply lookup_correct _ _ _ _ hist
    have := Finset.card_insert_le i ({j} : Finset V)
    rw [Finset.card_singleton] at this
    omega
  simp only [correction, double_eq, Matrix.of_apply, h]

/-- The diagonal counts every closed walk, independently of the off-diagonal correction. -/
theorem full_formula (t : ℕ) (hist : ∀ k ≤ t + 1, H k = redundant X k) (i j : V) :
    redundant X (t + 2) i j = if i = j then (X ^ (t + 2)) i i
    else (X * H (t + 1) + H (t + 1) * X - X * H t * X - correction X H t) i j := by
  by_cases hij : i = j
  · subst j
    simp [diagonal]
  rw [ite_eq_right hij, hist (t + 1) le_rfl, hist t (Nat.le_succ _),
    correction_eq X H t (fun k hk => hist k (Nat.le_succ_of_le hk))]
  exact two_sided X t i j hij

end MarkedPaths
