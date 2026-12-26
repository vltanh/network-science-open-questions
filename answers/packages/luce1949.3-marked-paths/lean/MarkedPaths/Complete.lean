module

public import MarkedPaths.Recurrence

public section

namespace MarkedPaths

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Every path contributes once per unmarked interior vertex. -/
private theorem incidence (X : Matrix V V ℤ) (t : ℕ) (S : Finset V) (i j : V)
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    ∑ x ∈ (insert i (insert j S))ᶜ, paths X t (insert x S) i j =
      ((t - 1 - S.card : ℕ) : ℤ) * paths X t S i j := by
  simp only [paths, Matrix.of_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  let w := List.ofFn f
  let C := (i :: w).toFinset
  let U := insert i (insert j S)
  have split (x : V) :
      term X (insert x S) i j w = if x ∈ C then term X S i j w else 0 := by
    by_cases hx : x ∈ C <;> simp only [term, Finset.insert_subset_iff, ← show C =
      (i :: w).toFinset from rfl, hx] <;> simp
  change (∑ x ∈ Uᶜ, term X (insert x S) i j w) = _ * term X S i j w
  simp_rw [split]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  by_cases good : finish i w = j ∧ (i :: w).Nodup ∧ S ⊆ C
  · have hC : C.card = t + 1 := by
      rw [show C = _ from rfl, List.toFinset_card_of_nodup good.2.1]
      simp [w]
    have hU : U.card = S.card + 2 := by
      unfold U
      rw [Finset.card_insert_of_notMem (by simp [hi, hne]), Finset.card_insert_of_notMem hj]
    have hsub : U ⊆ C := by
      rw [show U = insert i (insert j S) from rfl, Finset.insert_subset_iff,
        Finset.insert_subset_iff]
      refine ⟨by simp [C], ?_, good.2.2⟩
      rw [← good.1, show C = (i :: w).toFinset from rfl, List.mem_toFinset]
      exact finish_mem _ _
    have hc : (Uᶜ ∩ C).card = t - 1 - S.card := by
      rw [show Uᶜ ∩ C = C \ U by ext x; simp [and_comm], Finset.card_sdiff_of_subset hsub]
      omega
    rw [hc]
  · have hterm : term X S i j w = 0 := ite_eq_right good
    simp [hterm]

private lemma crowded (t : ℕ) (S : Finset V) (i j : V) (hj : j ∉ S)
    (hc : t + 2 ≤ S.card) : paths (complete V) (t + 1) S i j = 0 := by
  rw [← drop_ends, Finset.erase_eq_of_notMem (show j ∉ S.erase i by simp [hj])]
  apply overfull _ _ _ _ _ (by simp) (by simp [hj])
  by_cases h : i ∈ S
  · rw [Finset.card_erase_of_mem h]
    omega
  · rw [Finset.erase_eq_of_notMem h]
    omega

private theorem full_count (r : ℕ) (S : Finset V) (i j : V) (hs : S.card = r)
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    paths (complete V) (r + 1) S i j = (r.factorial : ℤ) := by
  induction r generalizing S i with
  | zero =>
    have h : S = ∅ := Finset.card_eq_zero.mp hs
    subst S
    rw [left_step, Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [paths, term, finish, weight, complete, hne]
    · intro u _ hu
      simp [paths, term, finish, hu]
    · simp
  | succ r ih =>
    rw [left_step, Finset.erase_eq_of_notMem hi, Matrix.mul_apply]
    calc
      _ = ∑ u : V, if u ∈ S then (r.factorial : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Matrix.sub_apply, crowded r (insert i S) u j (by simp [hj, Ne.symm hne])
          (by rw [Finset.card_insert_of_notMem hi]; omega), sub_zero]
        by_cases hu : u ∈ S
        · have hui : i ≠ u := fun e => hi (e.symm ▸ hu)
          have huj : u ≠ j := fun e => hj (e ▸ hu)
          rw [ite_eq_left hu, ← drop_ends, Finset.erase_eq_of_notMem
            (show j ∉ S.erase u by simp [hj]), ih _ u
              (by rw [Finset.card_erase_of_mem hu]; omega) (by simp) (by simp [hj]) huj]
          simp [complete, hui]
        · rw [ite_eq_right hu, overfull _ r S u j hu hj (by omega), mul_zero]
      _ = _ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hs,
          Nat.factorial_succ, Nat.cast_mul]

private theorem complete_spare (d t : ℕ) (S : Finset V) (i j : V)
    (hc : S.card + d + 1 = t) (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j)
    (hq : t + 1 ≤ Fintype.card V) :
    paths (complete V) t S i j =
      (((t - 1).factorial * (Fintype.card V - 2 - S.card).choose d : ℕ) : ℤ) := by
  induction d generalizing S with
  | zero =>
    rw [← hc, Nat.add_zero, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.mul_one]
    exact full_count _ _ _ _ rfl hi hj hne
  | succ d ih =>
    have h := incidence (complete V) t S i j hi hj hne
    rw [show t - 1 - S.card = d + 1 by omega] at h
    refine mul_left_cancel₀ (show ((d + 1 : ℕ) : ℤ) ≠ 0 by omega) ?_
    rw [← h]
    let m := Fintype.card V - 2 - (S.card + 1)
    have hm : Fintype.card V - 2 - S.card = m + 1 := by unfold m; omega
    calc
      _ = ∑ _x ∈ (insert i (insert j S))ᶜ,
          (((t - 1).factorial * m.choose d : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hx
        have hxcard := Finset.card_insert_of_notMem hx.2.2
        rw [ih (insert x S) (by omega) (by simp [hi, Ne.symm hx.1])
          (by simp [hj, Ne.symm hx.2.1]), hxcard]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
          Finset.card_insert_of_notMem (by simp [hne, hi]), Finset.card_insert_of_notMem hj,
          show Fintype.card V - (S.card + 1 + 1) = m + 1 by omega, hm]
        rw [← Nat.cast_mul, ← Nat.cast_mul]
        congr 1
        rw [Nat.mul_left_comm, Nat.add_one_mul_choose_eq, Nat.mul_comm _ (d + 1),
          Nat.mul_left_comm]

/-- Choose all remaining interior vertices and order the interior freely. -/
theorem complete_entry (t : ℕ) (S : Finset V) (i j : V) (hc : S.card < t)
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) (hq : t + 1 ≤ Fintype.card V) :
    paths (complete V) t S i j =
      (((t - 1).factorial * (Fintype.card V - 2 - S.card).choose (t - 1 - S.card) : ℕ) : ℤ) :=
  complete_spare _ _ _ _ _ (by omega) hi hj hne hq

end MarkedPaths
