module

public import MarkedPaths.Defs

public section

namespace MarkedPaths

variable {V A : Type*} [Ring A] [DecidableEq V] [Fintype V] (X : Matrix V V A)

omit [DecidableEq V] [Fintype V] in
private lemma finish_append (i j : V) (w : List V) : finish i (w ++ [j]) = j := by
  induction w generalizing i with
  | nil => rfl
  | cons u w ih => exact ih u

omit [DecidableEq V] [Fintype V] in
private lemma weight_append (i j : V) (w : List V) :
    weight X i (w ++ [j]) = weight X i w * X (finish i w) j := by
  induction w generalizing i with
  | nil => simp [weight, finish]
  | cons u w ih => simp [weight, finish, ih, mul_assoc]

omit [DecidableEq V] [Fintype V] in
lemma finish_mem (i : V) (w : List V) : finish i w ∈ i :: w := by
  induction w generalizing i with
  | nil => simp [finish]
  | cons u w ih => exact List.mem_cons_of_mem _ (ih u)

omit [DecidableEq V] in
private lemma sum_cons_word (g : List V → A) (n : ℕ) :
    (∑ f : Fin (n + 1) → V, g (List.ofFn f)) =
      ∑ u : V, ∑ f : Fin n → V, g (u :: List.ofFn f) := by
  let e := Fin.consEquiv (n := n) fun _ => V
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [e, Fin.consEquiv]

omit [DecidableEq V] in
private lemma sum_snoc_word (g : List V → A) (n : ℕ) :
    (∑ f : Fin (n + 1) → V, g (List.ofFn f)) =
      ∑ u : V, ∑ f : Fin n → V, g (List.ofFn f ++ [u]) := by
  let e := Fin.snocEquiv (n := n) fun _ => V
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun f _ => ?_
  rw [List.ofFn_succ']
  simp [e, Fin.snocEquiv, List.concat_eq_append]

private lemma all_walks (t : ℕ) (i j : V) :
    (∑ f : Fin t → V, if finish i (List.ofFn f) = j then weight X i (List.ofFn f) else 0) =
      (X ^ t) i j := by
  induction t generalizing i with
  | zero => simp [finish, weight, Matrix.one_apply]
  | succ t ih =>
    rw [sum_cons_word (fun w => if finish i w = j then weight X i w else 0),
      pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← ih u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : finish u (List.ofFn f) = j <;> simp [finish, weight, h]

/-- Partition all words by repetition. -/
theorem complement (t : ℕ) : paths X t ∅ = X ^ t - redundant X t := by
  apply eq_sub_iff_add_eq.mpr
  ext i j
  rw [Matrix.add_apply, paths, redundant, Matrix.of_apply, Matrix.of_apply,
    ← Finset.sum_add_distrib, ← all_walks]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : (i :: List.ofFn f).Nodup <;> simp [term, h]

omit [Fintype V] in
private lemma term_cons (S : Finset V) (i j u : V) (w : List V) :
    term X S i j (u :: w) = X i u *
      (term X (S.erase i) u j w - term X (insert i S) u j w) := by
  unfold term
  simp only [List.nodup_cons (a := i) (l := u :: w), List.toFinset_cons (a := i), Finset.subset_insert_iff,
    Finset.insert_subset_iff, List.mem_toFinset]
  by_cases h : i ∈ u :: w
  · simp only [Finset.erase_subset_iff_of_mem (List.mem_toFinset.mpr h)]
    simp [h]
  · simp [h, finish, weight, mul_ite]

/-- Prepend the first edge, excluding its initial vertex from the tail. -/
theorem left_step (t : ℕ) (S : Finset V) (i j : V) :
    paths X (t + 1) S i j =
      (X * (paths X t (S.erase i) - paths X t (insert i S))) i j := by
  rw [paths, Matrix.of_apply, sum_cons_word, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Matrix.sub_apply, paths, Matrix.of_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum, term_cons]

private lemma outgoing (S : Finset V) (i j : V) (w : List V) :
    ∑ u, term X S i u w * X u j =
      if (i :: w).Nodup ∧ S ⊆ (i :: w).toFinset
      then weight X i w * X (finish i w) j else 0 := by
  rw [Finset.sum_eq_single (finish i w)]
  · simp [term, ite_mul]
  · intro u _ hu
    simp [term, Ne.symm hu]
  · simp

private lemma term_snoc (S : Finset V) (i j v : V) (w : List V) :
    term X S i j (w ++ [v]) =
      if v = j then ∑ u,
        (term X (S.erase j) i u w - term X (insert j S) i u w) * X u j
      else 0 := by
  by_cases hv : v = j
  · subst v
    simp only [ite_true, sub_mul, Finset.sum_sub_distrib, outgoing]
    simp only [term, finish_append,
      weight_append, ← List.cons_append, true_and]
    have nd : ((i :: w) ++ [j]).Nodup ↔ j ∉ i :: w ∧ (i :: w).Nodup := by
      rw [List.nodup_append_comm]
      exact List.nodup_cons
    have vs : ((i :: w) ++ [j]).toFinset = insert j (i :: w).toFinset := by
      ext a
      simp [or_left_comm]
    simp only [nd, vs, Finset.subset_insert_iff, Finset.insert_subset_iff, List.mem_toFinset]
    by_cases h : j ∈ i :: w
    · simp only [Finset.erase_subset_iff_of_mem (List.mem_toFinset.mpr h)]
      simp [h]
    · simp [h]
  · simp [term, finish_append, hv]

/-- Append the last edge, excluding its terminal vertex from the prefix. -/
theorem right_step (t : ℕ) (S : Finset V) (i j : V) :
    paths X (t + 1) S i j =
      ((paths X t (S.erase j) - paths X t (insert j S)) * X) i j := by
  rw [paths, Matrix.of_apply, sum_snoc_word, Finset.sum_eq_single j]
  · simp only [term_snoc, ite_true]
    rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Matrix.sub_apply, paths, Matrix.of_apply, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
  · intro v _ hv
    simp [term_snoc, hv]
  · simp

/-- The two endpoints can be dropped from the required set. -/
theorem drop_ends (t : ℕ) (S : Finset V) (i j : V) :
    paths X t ((S.erase i).erase j) i j = paths X t S i j := by
  simp only [paths, Matrix.of_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : finish i (List.ofFn f) = j
  · have hi : i ∈ (i :: List.ofFn f).toFinset := by simp
    have hj : j ∈ (i :: List.ofFn f).toFinset := by
      rw [← h, List.mem_toFinset]
      exact finish_mem _ _
    simp only [term, Finset.erase_subset_iff_of_mem hj, Finset.erase_subset_iff_of_mem hi]
  · simp [term, h]

/-- A positive-length simple path has distinct endpoints. -/
theorem paths_diag (t : ℕ) (S : Finset V) (i : V) :
    paths X (t + 1) S i i = 0 := by
  rw [paths, Matrix.of_apply, sum_cons_word]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun f _ => ?_
  unfold term
  refine ite_eq_right fun h => ?_
  have he : finish u (List.ofFn f) = i := h.1
  have hi : i ∈ u :: List.ofFn f := he ▸ finish_mem u _
  exact (List.nodup_cons.mp h.2.1).1 hi

/-- The interior of a path of length t + 1 has room for at most t marks. -/
theorem overfull (t : ℕ) (S : Finset V) (i j : V)
    (hi : i ∉ S) (hj : j ∉ S) (h : t < S.card) :
    paths X (t + 1) S i j = 0 := by
  by_cases he : i = j
  · subst j
    exact paths_diag _ _ _ _
  rw [paths, Matrix.of_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  unfold term
  refine ite_eq_right fun hp => ?_
  have sub : insert i (insert j S) ⊆ (i :: List.ofFn f).toFinset := by
    rw [Finset.insert_subset_iff, Finset.insert_subset_iff]
    refine ⟨by simp, ?_, hp.2.2⟩
    rw [← hp.1, List.mem_toFinset]
    exact finish_mem _ _
  have hcard := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_insert_of_notMem (by simp [he, hi]),
    Finset.card_insert_of_notMem hj, List.length_cons, List.length_ofFn] at hcard
  omega

/-- All positive-length closed walks are redundant. -/
theorem diagonal (t : ℕ) (i : V) :
    redundant X (t + 1) i i = (X ^ (t + 1)) i i := by
  have h := paths_diag X t ∅ i
  rw [complement, Matrix.sub_apply, sub_eq_zero] at h
  exact h.symm

/-- A redundant tail and a simple tail revisiting the initial vertex are disjoint. -/
theorem one_sided (t : ℕ) (i j : V) :
    redundant X (t + 1) i j =
      (X * redundant X t) i j + (X * paths X t {i}) i j := by
  have h := left_step X t ∅ i j
  rw [Finset.erase_empty, complement, complement, pow_succ', mul_sub, mul_sub,
    Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, sub_sub,
    sub_right_inj] at h
  exact h

/-- A double repetition is a simple interior path marked at both exterior vertices. -/
theorem double_eq (t : ℕ) (i j : V) :
    double X t i j = if i = j then 0 else (X * paths X t {i, j} * X) i j := by
  by_cases he : i = j
  · simp [double, he]
  rw [double, Matrix.of_apply, ite_eq_right he, ite_eq_right he, mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_apply]
  simp only [paths, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [outgoing]
  simp [Finset.insert_subset_iff, mul_ite, mul_assoc]

/-- Two-sided extension for distinct endpoints. -/
theorem two_sided (t : ℕ) (i j : V) (hij : i ≠ j) :
    redundant X (t + 2) i j =
      (X * redundant X (t + 1) + redundant X (t + 1) * X -
        X * redundant X t * X - double X t) i j := by
  have hr : (X * paths X (t + 1) {i}) i j =
      (X * ((paths X t {i} - paths X t {i, j}) * X)) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [right_step, Finset.erase_eq_of_notMem (by simp [Ne.symm hij]),
      Finset.pair_comm j i]
  have hl : (X * paths X t {i} * X) i j =
      ((redundant X (t + 1) - X * redundant X t) * X) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.sub_apply, one_sided, add_sub_cancel_left]
  rw [one_sided, hr, ← mul_assoc, mul_sub, sub_mul, Matrix.sub_apply, hl,
    sub_mul, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply,
    double_eq, ite_eq_right hij, add_sub_assoc, add_sub_assoc]

end MarkedPaths
