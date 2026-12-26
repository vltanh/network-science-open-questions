module

public import BinaryRoots.Linear

public section

open Matrix Module

namespace BinaryRoots

/-- Successively cut a finite-dimensional space by coordinate kernels. -/
private lemma coordinates {M I : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (e : I → M →ₗ[ℝ] ℝ)
    (he : ∀ x, (∀ i, e i x = 0) → x = 0) (C : Submodule ℝ M) :
    ∃ F : Finset I, F.card ≤ finrank ℝ C ∧
      ∀ x ∈ C, (∀ i ∈ F, e i x = 0) → x = 0 := by
  classical
  by_cases h : ∃ x ∈ C, x ≠ (0 : M)
  · obtain ⟨x, hx, hn⟩ := h
    have hnz : ¬ ∀ i, e i x = 0 := fun hz => hn (he x hz)
    obtain ⟨i, hi⟩ := not_forall.mp hnz
    let H := C ⊓ LinearMap.ker (e i)
    have hl : H < C := lt_of_le_not_ge inf_le_left (fun hh => hi (hh hx).2)
    have hd := Submodule.finrank_lt_finrank_of_lt hl
    obtain ⟨F, hf, hF⟩ := coordinates e he H
    refine ⟨insert i F, (Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ hf).trans hd), fun y hy hfy => ?_⟩
    exact hF y ⟨hy, hfy i (Finset.mem_insert_self _ _)⟩
      fun j hj => hfy j (Finset.mem_insert_of_mem hj)
  · exact ⟨∅, by simp, fun x hx _ => by_contra fun hn => h ⟨x, hx, hn⟩⟩
termination_by finrank ℝ C

variable {V : Type*} [Fintype V] {B : Matrix V V ℝ}

/-- The dimension of the homogeneous solution space bounds the number of bits needed. -/
theorem dimension_bound (hg : excess B = 0) (hf : FewZeros B) :
    Nat.card {X : Matrix V V ℝ // Binary X ∧ X * X = B} ≤
      2 ^ finrank ℝ (Submodule.span ℝ {D | Constraints B D}) := by
  let e := fun p : V × V => Matrix.entryLinearMap ℝ ℝ p.1 p.2
  obtain ⟨F, hn, hF⟩ := coordinates e (fun A h => Matrix.ext fun i j => h (i, j))
    (Submodule.span ℝ {D | Constraints B D})
  have hdet : Detects B F := fun D hd hh => hF D (Submodule.subset_span hd) hh
  exact (count_roots hg hf hdet).trans (Nat.pow_le_pow_right (by decide) hn)

variable [DecidableEq V]

omit [Fintype V] in
private lemma edge_coordinates (T : Finset V) :
    ∃ F : Finset (V × V), F.card ≤ T.card.choose 2 ∧
    ∀ i ∈ T, ∀ j ∈ T, i = j ∨ (i, j) ∈ F ∨ (j, i) ∈ F := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨F, hn, hF⟩ := ih
    let A := T.image (fun i => (a, i))
    refine ⟨A ∪ F, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right]
      exact (Finset.card_union_le A F).trans (Nat.add_le_add Finset.card_image_le hn)
    intro i hi j hj
    rcases Finset.mem_insert.mp hi with rfl|hiT <;>
      rcases Finset.mem_insert.mp hj with rfl|hjT
    · exact .inl rfl
    · exact .inr (.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hjT)))
    · exact .inr (.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiT)))
    rcases hF i hiT j hjT with h|h|h
    · exact .inl h
    · exact .inr (.inl (Finset.mem_union_right _ h))
    · exact .inr (.inr (Finset.mem_union_right _ h))

/-- Only the off-diagonal pairs on residual pivot labels are needed. -/
theorem defect_bound (hg : excess B = 0) (hf : FewZeros B) :
    Nat.card {X : Matrix V V ℝ // Binary X ∧ X * X = B} ≤
      2 ^ (finrank ℝ (Submodule.span ℝ {v | Residual B v})).choose 2 := by
  obtain ⟨T, ht, hT⟩ := coordinates (fun i : V => LinearMap.proj i)
    (fun v h => funext fun i => h i) (Submodule.span ℝ {v | Residual B v})
  obtain ⟨F, hn, hF⟩ := edge_coordinates T
  suffices Detects B F from (count_roots hg hf this).trans
    (Nat.pow_le_pow_right (by decide) (hn.trans (Nat.choose_le_choose 2 ht)))
  intro D hd hz
  have hsym : ∀ i j, D i j = D j i := fun i j => congrArg (fun A => A j i) hd.1
  have col : ∀ j, D.col j ∈ Submodule.span ℝ {v | Residual B v} := by
    intro j
    rw [← Matrix.mulVec_single_one]
    exact Submodule.subset_span (constraints_range hd _)
  have hblock : ∀ j ∈ T, D.col j = 0 := by
    intro j hj
    apply hT _ (col j)
    intro i hi
    change D i j = 0
    rcases hF i hi j hj with e|e|e
    · exact e ▸ hd.2.1 i
    · exact hz _ e
    · exact (hsym i j).trans (hz _ e)
  apply Matrix.ext_col
  intro j
  exact hT _ (col j) fun i hi => (hsym i j).trans (congrFun (hblock i hi) j)

end BinaryRoots
