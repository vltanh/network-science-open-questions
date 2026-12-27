module

public import PathMinors.Orbit

@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

namespace PathMinors

variable {V R : Type} [CommRing R] [Fintype V]

theorem cut_row (f : Perm V) (w : V → R) (z j : V) :
    residual (cycle f w) (cut f z) z j = paths (cycle f w) z j := by
  simp [residual_apply, cut]

theorem other_row {f : Perm V} (h : Circuit f) (w : V → R) {z i : V} (ne : i ≠ z) (j : V) :
    residual (cycle f w) (cut f z) i j =
      if i = j then 1 - ∏ x, w x else 0 := by
  rw [residual_apply, sum_eq_single (f i)]
  · rw [ite_eq_left (show cut f z i (f i) from ⟨ne, rfl⟩)]
    have a : cycle f w i (f i) = w i := by simp [cycle]
    rw [a]
    by_cases e : i = j
    · subst j
      rw [diagonal, return_weight h w, ite_eq_left rfl]
    · rw [ite_eq_right e, next_step f w e, sub_self]
  · intro k _ e
    simp [cut, Ne.symm e]
  · simp

theorem pivot {f : Perm V} (h : Circuit f) (w : V → R) (i z : V) :
    residual (cycle f w) (cut f z) i z = if i = z then 1 else 0 := by
  by_cases e : i = z
  · subst i
    rw [cut_row, diagonal, ite_eq_left rfl]
  · rw [other_row h w e, ite_eq_right e, ite_eq_right e]

theorem cut_term {f : Perm V} (h : Circuit f) (w : V → R)
    (U : Finset V) (τ σ : Perm V) {a : V} (ha : a ∈ U) :
    (∏ x, if x ∈ U then residual (cycle f w) (cut f (τ a)) (σ x) (τ x)
       else edge (cycle f w) (cut f (τ a)) (σ x) x) =
    (1 - ∏ y, w y) ^ (#U - 1) * ∏ x,
      if x ∈ U then (if σ x = τ x then 1 else 0) else edge (cycle f w) (cut f (τ a)) (σ x) x := by
  by_cases e : σ a = τ a
  · have scalar : (1 - ∏ y, w y) ^ (#U - 1) =
        ∏ x, if x ∈ U.erase a then 1 - ∏ y, w y else 1 := by
      rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const, card_erase_of_mem ha]
    rw [scalar, ← prod_mul_distrib]
    apply prod_congr rfl
    intro x _
    by_cases q : x = a
    · subst x
      simp only [ha, pivot h w, notMem_erase, ite_false, ite_true, one_mul]
    have side : σ x ≠ τ a := by rw [← e]; exact σ.injective.ne q
    by_cases u : x ∈ U
    · rw [ite_eq_left u, ite_eq_left u, ite_eq_left (mem_erase.mpr ⟨q, u⟩), other_row h w side]
      split <;> simp
    · simp [u]
  · rw [prod_eq_zero (mem_univ a) (by rw [ite_eq_left ha, pivot h w, ite_eq_right e])]
    conv_rhs =>
      rhs
      rw [prod_eq_zero (mem_univ a) (by rw [ite_eq_left ha, ite_eq_right e])]
    rw [mul_zero]

/-- The minor is the line linking sum times a power of the circuit factor. See `thm:circuit`. -/
theorem cycle_minors {f : Perm V} (h : Circuit f) (w : V → R)
    (U : Finset V) (τ : Perm V) {a : V} (ha : a ∈ U) :
    minor (paths (cycle f w)) U τ =
      (1 - ∏ x, w x) ^ (#U - 1) * linking (cycle f w) (cut f (τ a)) U τ := by
  rw [minor_sum _ (cut_acyclic h (τ a)), linking, mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [cut_term h w U τ σ ha, mul_left_comm]

theorem linking_full (A : Matrix V V R) (D : V → V → Prop) :
    linking A D univ 1 = 1 := by
  rw [linking, sum_eq_single (1 : Perm V)]
  · simp
  · intro σ _ ne
    have diff : ∃ i, σ i ≠ i := by
      by_contra d
      push Not at d
      exact ne (Equiv.ext d)
    obtain ⟨i, hi⟩ := diff
    rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
  · simp

/-- Chaiken's directed cycle identity. See `cor:full`. -/
theorem full_cycle {f : Perm V} (h : Circuit f) (w : V → R) :
    (paths (cycle f w)).det = (1 - ∏ x, w x) ^ (Fintype.card V - 1) := by
  cases isEmpty_or_nonempty V with
  | inl h0 => simp
  | inr h1 =>
    obtain ⟨a⟩ := h1
    rw [← board_full, cycle_minors h w univ 1 (mem_univ a), linking_full, card_univ, mul_one]

end PathMinors
