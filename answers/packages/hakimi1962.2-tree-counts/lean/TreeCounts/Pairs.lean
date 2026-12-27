module

public import TreeCounts.Localization
public import TreeCounts.Variance

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts.Pairs

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ}

def LT (i j : V) := Fintype.equivFin V i < Fintype.equivFin V j

abbrev Edge (V : Type*) [Fintype V] := {z : V × V // LT z.1 z.2}

def graph (V : Type*) [Fintype V] : Graph V (Edge V) where
  left e := e.1.1
  right e := e.1.2

omit [DecidableEq V] in
lemma unequal (e : Edge V) : e.1.1 ≠ e.1.2 :=
  fun he => (show Fintype.equivFin V e.1.1 < Fintype.equivFin V e.1.2 from e.2).ne
    (congrArg (Fintype.equivFin V) he)

omit [DecidableEq V] in
lemma all (f : V → V → ℝ) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ e : Edge V, (f e.1.1 e.1.2 + f e.1.2 e.1.1) := by
  let T : Finset (V × V) := univ.filter fun z => LT z.1 z.2
  have hh (z : V × V) : z ∈ T ↔ LT z.1 z.2 := by simp [T]
  rw [← sum_subtype T hh (fun z => f z.1 z.2 + f z.2 z.1),sum_add_distrib]
  unfold T
  rw [sum_filter,sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [sum_comm (f := fun i j => if LT i j then f j i else 0),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (Fintype.equivFin V i) (Fintype.equivFin V j) with h|h|h
  · simp [LT,h,not_lt_of_ge h.le]
  · have he := (Fintype.equivFin V).injective h
    rw [he]
    simp [hd]
  simp [LT,h,not_lt_of_ge h.le]

lemma card (V : Type*) [Fintype V] [DecidableEq V] :
    (Fintype.card (Edge V) : ℝ) = pairs V := by
  have h := all (V := V) (fun i j => if i = j then 0 else 1) (by simp)
  rw [pair_sum] at h
  simp only [ite_eq_right (unequal _),ite_eq_right (Ne.symm (unequal _)),sum_const,card_univ,
    nsmul_eq_mul] at h
  linarith

noncomputable def restrict (A : Matrix V V ℝ) (e : Edge V) := A e.1.1 e.1.2

noncomputable def expand (y : Edge V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if h : LT i j then y ⟨(i,j),h⟩ else
    if h : LT j i then y ⟨(j,i),h⟩ else 0

omit [DecidableEq V] in
lemma restricted (y : Edge V → ℝ) (e : Edge V) : restrict (expand y) e = y e := by
  simp [restrict,expand,e.2]

omit [DecidableEq V] in
lemma expand_sym (y : Edge V → ℝ) : (expand y).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  by_cases h : LT i j
  · have hn : ¬LT j i := not_lt_of_ge (le_of_lt h)
    simp [expand,h,hn]
  simp [expand,h]

omit [DecidableEq V] in
lemma expand_diag (y : Edge V → ℝ) (i : V) : expand y i i = 0 := by simp [expand,LT]

omit [DecidableEq V] in
lemma expand_whole {y : Edge V → ℝ} (hy : ∀ e, ∃ z : ℤ, y e = z) : Whole (expand y) := by
  intro i j
  simp only [expand,Matrix.of_apply]
  split
  · exact hy _
  split
  · exact hy _
  exact ⟨0,by simp⟩

omit [DecidableEq V] in
lemma row (ha : A.IsHermitian) (hd : ∀ i, A i i = 0) (v : V) :
    degree A v = ∑ e ∈ (graph V).star v, restrict A e := by
  have ht := all (fun i j => if i = v then A i j else 0) (by simp [hd])
  simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,↓reduceIte] at ht
  rw [degree,ht,Graph.star,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [show A e.1.2 e.1.1 = A e.1.1 e.1.2 from ha.apply _ _]
  by_cases hl : e.1.1 = v <;> by_cases hr : e.1.2 = v
  · exact (unequal e (hl.trans hr.symm)).elim
  all_goals simp [hl,hr,Graph.hits,graph,restrict]

end TreeCounts.Pairs
