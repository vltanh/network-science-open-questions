module

public import TreeCounts.Cofactor

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ}

/-- The parameters p are the square roots of the weights w. -/
noncomputable def total (p : V → ℝ) := ∑ i, p i ^ 2

noncomputable def pairs (V : Type*) [Fintype V] : ℝ :=
  ((Fintype.card V : ℝ)^2 - Fintype.card V) / 2

noncomputable def centre (p : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i = j then 0 else (p i * p j)^2 / total p

noncomputable def degree (X : Matrix V V ℝ) (i : V) := ∑ j, X i j

noncomputable def lap (X : Matrix V V ℝ) := diagonal (degree X) - X

/-- Principal cofactor at h. -/
noncomputable def count (h : V) (X : Matrix V V ℝ) := (lap X).adjugate h h

structure Feasible (p : V → ℝ) (X : Matrix V V ℝ) : Prop where
  symm : X.IsHermitian
  loopless : ∀ i, X i i = 0
  nonneg : ∀ i j, 0 ≤ X i j
  rows : ∀ i, degree X i = degree (centre p) i

def Whole (X : Matrix V V ℝ) := ∀ i j, ∃ z : ℤ, X i j = z

structure Maximizes (p : V → ℝ) (h : V) (X : Matrix V V ℝ) : Prop extends Feasible p X where
  integral : Whole X
  greatest : ∀ Y, Feasible p Y → Whole Y → count h Y ≤ count h X

structure Calibrated (p : V → ℝ) (d : V → ℕ) : Prop where
  pos : ∀ i, 0 < p i
  positive : ∀ i, 0 < d i
  prescribed : ∀ i, degree (centre p) i = d i
  even : Even (∑ i, d i)

noncomputable def deviation (p : V → ℝ) (X : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (X i j - centre p i j) / (p i * p j)

omit [DecidableEq V] in
lemma total_pos (hp : ∀ i, 0 < p i) (v : V) : 0 < total p :=
  sum_pos' (fun _ _ => sq_nonneg _) ⟨v,mem_univ _,pow_pos (hp v) _⟩

lemma centre_feasible (p : V → ℝ) : Feasible p (centre p) := by
  have ht : 0 ≤ total p := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨IsHermitian.ext ?_, ?_, ?_, fun _ => rfl⟩
  · intro i j
    by_cases hij : i = j <;> simp [centre,hij,Ne.symm, mul_comm]
  · simp [centre]
  intro i j
  simp only [centre, Matrix.of_apply]
  split <;> positivity

lemma centre_degree (p : V → ℝ) (i : V) (hp : ∀ j, 0 < p j) :
    degree (centre p) i = p i ^ 2 - p i ^ 4 / total p := by
  have ht := total_pos hp i
  have he (j : V) : centre p i j = (p i)^2 * p j^2 / total p -
      (if j = i then p i^4 / total p else 0) := by
    by_cases h : i = j
    · subst j
      simp [centre]
      ring
    simp [centre,h,Ne.symm h,mul_pow]
  simp only [degree, he, sum_sub_distrib, ← sum_div,← mul_sum, sum_ite_eq', mem_univ,↓reduceIte]
  change p i ^ 2 * total p / total p - _ = _
  rw [mul_div_cancel_right₀ _ ht.ne']

lemma entry_le_degree (h : Feasible p A) (i j : V) :
    A i j ≤ degree (centre p) i := by
  rw [← h.rows]
  exact single_le_sum (f := A i) (fun _ _ => h.nonneg _ _) (mem_univ _)

lemma degree_bound (hp : ∀ i, 0 < p i) (i : V) :
    degree (centre p) i ≤ total p / 4 := by
  rw [centre_degree p i hp]
  have ht := total_pos hp i
  field_simp
  nlinarith [sq_nonneg (total p - 2*p i^2)]

lemma dev_symm (ha : Feasible p A) : (deviation p A).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  have h : A j i = A i j := ha.symm.apply i j
  have h' : centre p j i = centre p i j := (centre_feasible p).symm.apply i j
  simp [deviation,h,h',mul_comm]

lemma dev_trace (ha : Feasible p A) : (deviation p A).trace = 0 := by
  simp [trace,deviation,ha.loopless,(centre_feasible p).loopless]

lemma pair_sum : ∑ i : V, ∑ j : V, (if i = j then (0:ℝ) else 1) = 2 * pairs V := by
  have h (i j : V) : (if i = j then (0:ℝ) else 1) = 1 - if i = j then (1:ℝ) else 0 := by
    split <;> simp
  simp [pairs,h,sum_sub_distrib]
  ring

end TreeCounts
