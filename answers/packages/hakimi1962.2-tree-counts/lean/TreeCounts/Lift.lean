module

public import TreeCounts.Optimal
public import TreeCounts.Circulation

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ}

noncomputable def liftFlow (D : Matrix V V ℝ) (u v : V × Bool) : ℝ :=
  if u.2 = v.2 then 0 else max (if u.2 then D u.1 v.1 else -D u.1 v.1) 0

noncomputable def liftBound (D : Matrix V V ℝ) (T : V → V → ℝ) (u v : V × Bool) : ℝ :=
  if 0 < liftFlow D u v then T u.1 v.1 else 0

omit [DecidableEq V] in
lemma lift_sum (D : Matrix V V ℝ) {T : V → V → ℝ} (hn : ∀ i j, 0 ≤ T i j) :
    (∑ u, ∑ v, liftBound D T u v) ≤ ∑ i, ∑ j, T i j := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [liftBound,liftFlow,↓reduceIte,Bool.false_eq_true,lt_max_iff,
    lt_self_iff_false, or_false]
  rcases lt_trichotomy (D i j) 0 with h|h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h,hn i j]
  simp [h,not_lt.mpr h.le]

omit [DecidableEq V] in
lemma lift_conserved (hs : A.IsHermitian) (hz : ∀ i, ∑ j, A i j = 0) :
    Conserved (liftFlow A) := by
  have he (i : V) : ∑ j, max (A i j) 0 = ∑ j, max (-A i j) 0 := by
    have h (j : V) : max (A i j) 0 - max (-A i j) 0 = A i j := by
      rcases le_total 0 (A i j) with h|h <;>
        simp [h,neg_nonpos.mpr,neg_nonneg.mpr]
    rw [← sub_eq_zero,← sum_sub_distrib]
    simp only [h,hz]
  rintro ⟨i,b⟩
  have hem (j : V) : A j i = A i j := hs.apply _ _
  cases b <;> simp [Fintype.sum_prod_type,liftFlow,hem,he]

noncomputable def projectFlow (H : (V × Bool) → (V × Bool) → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (H (i,true) (j,false) + H (j,true) (i,false)) -
    (H (i,false) (j,true) + H (j,false) (i,true))

omit [Fintype V] [DecidableEq V] in
lemma project_symm (H : (V × Bool) → (V × Bool) → ℝ) : (projectFlow H).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [projectFlow,add_comm]

omit [DecidableEq V] in
lemma project_zero {H : (V × Bool) → (V × Bool) → ℝ} (h : Conserved H)
    (he : ∀ i j t, H (i,t) (j,t) = 0) (i : V) :
    ∑ j, projectFlow H i j = 0 := by
  have ha := h (i,true)
  have hb := h (i,false)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,he,zero_add,add_zero] at ha hb
  simp only [projectFlow,Matrix.of_apply,sum_sub_distrib,sum_add_distrib]
  linarith

/-- A degree-preserving perturbation directed toward the real centre. -/
structure Step (p : V → ℝ) (A G : Matrix V V ℝ) : Prop where
  symm : G.IsHermitian
  integral : Whole G
  zero : ∀ i, ∑ j, G i j = 0
  used : ∃ i j, G i j ≠ 0
  moves : ∀ i j, G i j = 0 ∨
    (0 < G i j ∧ G i j ≤ 2 ∧ cutoff p A i j < A i j - centre p i j) ∨
    (-2 ≤ G i j ∧ G i j < 0 ∧ cutoff p A i j < -(A i j - centre p i j))

end TreeCounts
