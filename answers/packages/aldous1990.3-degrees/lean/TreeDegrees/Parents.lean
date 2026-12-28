module

public import TreeDegrees.Defs

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

variable {a b : ℕ}

def row (i : V a b) (p : Option (V a b)) (j : V a b) : ℝ :=
  (if i = j then 1 else 0) - (if p = some j then 1 else 0)

def parentMatrix (f : Parents a b) : Matrix (V a b) (V a b) ℝ :=
  Matrix.of fun i => row i (f i)

private lemma detRooted (f : Parents a b) (h : Rooted f) :
    (parentMatrix f).det = 1 := by
  have hfix (i : V a b) : f i ≠ some i := by
    simpa using h {i} (singleton_nonempty i)
  rw [← det_transpose, Matrix.det_apply', sum_eq_single (1 : Equiv.Perm (V a b))]
  · simp [parentMatrix, row, hfix]
  · intro σ _ hσ
    let S := univ.filter fun i => σ i ≠ i
    have hS : S.Nonempty := by
      by_contra hS
      apply hσ
      ext i
      change σ i = i
      by_contra hi
      exact hS ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    obtain ⟨i, hi, hout⟩ := h S hS
    have hi' := (mem_filter.mp hi).2
    have hj : σ i ∈ S := mem_filter.mpr ⟨mem_univ _, fun e => hi' (σ.injective e)⟩
    rw [prod_eq_zero (mem_univ i), mul_zero]
    simp [parentMatrix, row, Ne.symm hi', hout _ hj]
  · exact fun h => (h (mem_univ _)).elim

private def trapped (f : Parents a b) (i : V a b) : Prop :=
  ∃ S : Finset (V a b), i ∈ S ∧ ∀ j ∈ S, ∃ k ∈ S, f j = some k

private lemma trapped_iff (f : Parents a b) (i j : V a b) (h : f i = some j) :
    trapped f i ↔ trapped f j := by
  constructor
  · rintro ⟨S, hi, hc⟩
    obtain ⟨k, hk, h'⟩ := hc i hi
    have : k = j := Option.some.inj (h'.symm.trans h)
    exact ⟨S, this ▸ hk, hc⟩
  · rintro ⟨S, hj, hc⟩
    refine ⟨insert i S, mem_insert_self _ _, ?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hmem
    · exact ⟨j, mem_insert_of_mem hj, h⟩
    obtain ⟨l, hl, hfl⟩ := hc k hmem
    exact ⟨l, mem_insert_of_mem hl, hfl⟩

private lemma detTrapped (f : Parents a b) (h : ¬ Rooted f) :
    (parentMatrix f).det = 0 := by
  unfold Rooted at h
  push Not at h
  obtain ⟨S, ⟨i, hi⟩, hc⟩ := h
  let v : V a b → ℝ := fun j => if trapped f j then 1 else 0
  have hv : v i = 1 := ite_eq_left (show trapped f i from ⟨S, hi, hc⟩)
  have hnull : parentMatrix f *ᵥ v = 0 := by
    funext j
    simp only [mulVec, dotProduct, parentMatrix, of_apply, row, sub_mul,
      ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, Pi.zero_apply]
    cases hj : f j with
    | none =>
      have ht : ¬trapped f j := by
        rintro ⟨T, hj', hT⟩
        obtain ⟨k, _, hk⟩ := hT j hj'
        simp [hj] at hk
      simp [v, ht]
    | some k =>
      simp [v, trapped_iff f j k hj]
  apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hnull (i := i)
  rw [hv]
  exact one_mem _

lemma parentDet (f : Parents a b) :
    (parentMatrix f).det = if Rooted f then 1 else 0 := by
  split
  · exact detRooted f ‹_›
  · exact detTrapped f ‹_›

end TreeDegrees
