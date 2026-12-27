module

public import PathMinors.Diagrams

@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

namespace PathMinors

variable {V R : Type} [CommRing R] [Fintype V]

omit [Fintype V] in
theorem successor {f : Perm V} {w : V → R} (x : V) (l : List V)
    (nz : cost (cycle f w) x l ≠ 0) {i : V} (mem : i ∈ x :: l) (ne : i ≠ finish x l) :
    f i ∈ l := by
  induction l generalizing x with
  | nil => simp [finish] at mem ne; exact (ne mem).elim
  | cons y l ih =>
    rw [cost, cycle, Matrix.of_apply] at nz
    rcases List.mem_cons.mp mem with rfl | m
    · have e : f i = y := by
        by_contra a
        simp [a] at nz
      exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (ih y (right_ne_zero_of_mul nz) m ne))

/-- A successor path to a different target cannot revisit its start. See `lem:step`. -/
theorem next_step (f : Perm V) (w : V → R) {i j : V} (ne : i ≠ j) :
    paths (cycle f w) i j = w i * paths (cycle f w) (f i) j := by
  rw [start, ite_eq_right ne, zero_add, sum_eq_single (f i)]
  · rw [paths, Matrix.of_apply, mul_sum]
    apply sum_congr rfl
    intro l hl
    by_cases m : i ∈ f i :: l
    · obtain ⟨nd, fin⟩ := (mem_simple _ _ _).mp hl
      have z : cost (cycle f w) (f i) l = 0 := by
        by_contra a
        have h := successor (f i) l a m (by rw [fin]; exact ne)
        exact (List.nodup_cons.mp nd).1 h
      rw [z]
      simp
    · rw [ite_eq_left m]
      simp [cycle]
  · intro k _ ne
    simp [cycle, Ne.symm ne]
  · simp

theorem orbit_ne {f : Perm V} (h : Circuit f) (i : V) {k : ℕ}
    (lo : 0 < k) (hi : k < Fintype.card V) : (⇑f)^[k] i ≠ i := by
  intro e
  have eq : (⟨k, hi⟩ : Fin (Fintype.card V)) = ⟨0, lo.trans hi⟩ := (h i).1.1 e
  exact lo.ne' (congrArg Fin.val eq)

theorem accumulate {f : Perm V} (h : Circuit f) (w : V → R) (i : V) (k : ℕ)
    (lo : 1 ≤ k) (hi : k ≤ Fintype.card V) :
    (∏ x ∈ range k, w ((⇑f)^[x] i)) * paths (cycle f w) ((⇑f)^[k] i) i =
      w i * paths (cycle f w) (f i) i := by
  induction k, lo using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [prod_range_succ, mul_assoc, Function.iterate_succ_apply',
      ← next_step f w (orbit_ne h i hk hi)]
    exact ih (Nat.le_of_succ_le hi)

/-- The final step around the circuit gives its entire weight. See `lem:return`. -/
theorem return_weight {f : Perm V} (h : Circuit f) (w : V → R) (i : V) :
    w i * paths (cycle f w) (f i) i = ∏ x, w x := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have e := accumulate h w i (Fintype.card V) hn le_rfl
  rw [(h i).2, diagonal, mul_one] at e
  rw [← e, ← Fin.prod_univ_eq_prod_range (fun k => w ((⇑f)^[k] i))]
  exact Fintype.prod_equiv (Equiv.ofBijective _ (h i).1) _ w (fun _ => rfl)

/-- Removing the step out of a vertex breaks the circuit. See `lem:cut`. -/
theorem cut_acyclic {f : Perm V} (h : Circuit f) (z : V) : Acyclic (cut f z) := by
  refine ⟨?_, ?_⟩
  · intro i a
    have e : ∀ n : ℕ, (⇑f)^[n] i = i := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, a.2]
    obtain ⟨k, hk⟩ := (h i).1.2 z
    exact a.1 ((e k.val).symm.trans hk)
  intro σ e
  ext i
  change σ i = i
  by_contra ne
  have walk (x : V) (m : σ x ≠ x) : x ≠ z ∧ σ (f x) ≠ f x := by
    let y := σ.symm x
    have eq : σ y = x := σ.apply_symm_apply x
    have ny : σ y ≠ y := fun a => m (by rw [← eq]; exact congrArg σ a)
    have d := e y ny
    rw [cut, eq] at d
    exact ⟨d.1, by rw [d.2]; exact ny⟩
  have moved (n : ℕ) : σ ((⇑f)^[n] i) ≠ (⇑f)^[n] i := by
    induction n with
    | zero => exact ne
    | succ n ih => rw [Function.iterate_succ_apply']; exact (walk _ ih).2
  obtain ⟨k, hk⟩ := (h i).1.2 z
  exact (walk _ (moved k.val)).1 hk

end PathMinors
