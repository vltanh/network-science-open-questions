module

public import MarkedPaths.Tables

public section

namespace MarkedPaths

variable {V A : Type*} [Ring A] [DecidableEq V] [Fintype V] (X : Matrix V V A)

omit [Fintype V] in
private lemma isolate_weight (a i u : V) (w : List V) :
    weight (isolate X a) i (u :: w) =
      if a ∈ i :: u :: w then 0 else weight X i (u :: w) := by
  induction w generalizing i u with
  | nil => simp [weight, isolate, eq_comm]
  | cons v w ih =>
    rw [weight, ih, weight, isolate, Matrix.of_apply]
    by_cases hi : a = i
    · simp [hi]
    by_cases hu : a ∈ u :: v :: w
    · rw [ite_eq_left hu, mul_zero, ite_eq_left (List.mem_cons_of_mem _ hu)]
    · have hn : u ≠ a := by
        intro h
        exact hu (h ▸ List.mem_cons_self)
      rw [ite_eq_right hu, ite_eq_right (not_or.mpr ⟨Ne.symm hi, hn⟩),
        ite_eq_right (by simpa only [List.mem_cons, not_or] using And.intro hi hu)]
      simp [weight]

/-- Isolating a vertex drops precisely the positive-length paths marked at it. -/
theorem isolate_eq (t : ℕ) (a : V) :
    paths (isolate X a) (t + 1) ∅ = paths X (t + 1) ∅ - paths X (t + 1) {a} := by
  ext i j
  simp only [Matrix.sub_apply, paths, Matrix.of_apply, List.ofFn_succ,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  generalize f 0 = u
  generalize List.ofFn (fun k : Fin t => f k.succ) = w
  simp only [term, isolate_weight, Finset.singleton_subset_iff, List.mem_toFinset]
  by_cases h : a ∈ i :: u :: w <;> simp [h]

/-- The deleted-vertex variant uses the redundancy matrix on an isolated row and column. -/
theorem deletion_formula (t : ℕ) (i j : V) :
    redundant X (t + 2) i j =
      (X ^ (t + 2) - X * ((isolate X i) ^ (t + 1) -
        redundant (isolate X i) (t + 1))) i j := by
  have h := left_step X (t + 1) ∅ i j
  rw [Finset.erase_empty, show insert i (∅ : Finset V) = {i} by rfl, ← isolate_eq,
    complement, complement, Matrix.sub_apply] at h
  rw [Matrix.sub_apply, ← h, sub_sub_cancel]

/-- Once there are more positions than vertices every walk is redundant. -/
theorem saturation (t : ℕ) (ht : Fintype.card V ≤ t) : redundant X t = X ^ t := by
  have h : paths X t ∅ = 0 := by
    ext i j
    rw [paths, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun f _ => ?_
    unfold term
    refine ite_eq_right fun hw => ?_
    have hcard := Finset.card_le_univ (i :: List.ofFn f).toFinset
    rw [List.toFinset_card_of_nodup hw.2.1, List.length_cons, List.length_ofFn] at hcard
    omega
  rw [complement, sub_eq_zero] at h
  exact h.symm

end MarkedPaths
