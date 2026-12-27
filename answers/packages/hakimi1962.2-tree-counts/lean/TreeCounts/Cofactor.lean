module

public import TreeCounts.Resolvent

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ}

lemma det_row_shifts (h : V) (c : V → ℝ)
    (hA : ∀ i, A i = B i + c i • B h) (hc : c h = 0) : A.det = B.det := by
  let M (S : Finset V) : Matrix V V ℝ := Matrix.of fun i =>
    if i ∈ S then B i + c i • B h else B i
  have hh (S : Finset V) : M S h = B h := by funext j; simp [M,hc]
  have hd (S : Finset V) : (M S).det = B.det := by
    induction S using Finset.induction_on with
    | empty => have : M ∅ = B := by ext; simp [M]
               rw [this]
    | @insert a S ha ih =>
      by_cases he : a = h
      · have : M (insert a S) = M S := by
          ext i j
          by_cases e : i = a
          · subst i a
            rw [hh,hh]
          simp [M,e]
        rw [this,ih]
      have hm : M (insert a S) = (M S).updateRow a (M S a + c a • M S h) := by
        ext i j
        by_cases e : i = a <;> simp [Matrix.updateRow_apply,hh,M,e,ha]
      rw [hm,det_updateRow_add_smul_self _ he,ih]
  have ht : M univ = A := by ext i j; simp [M,hA i]
  rw [← ht,hd]

lemma update_weighted (h : V) (w : V → ℝ) (hz : ∀ i, ∑ j, A i j = 0) :
    (A.updateRow h w).det = (∑ i, w i) * A.adjugate h h := by
  let M (u : V → ℝ) := A.updateRow h u
  let N (u : V → ℝ) := (M u).updateCol h (Pi.single h (∑ i, u i))
  have he (u : V → ℝ) : (N u).det = (M u).det := by
    have ht : Pi.single h (∑ i, u i) =
        (fun k => ∑ i, (1:ℝ) • (M u) k i) := by
      ext k
      by_cases e : k = h <;> simp [M,updateRow_apply,e,hz]
    unfold N
    rw [ht,det_updateCol_sum _ h (fun _ => (1:ℝ)),one_smul]
  have hr : (M w).det = (∑ i, w i) * ((M w).updateCol h (Pi.single h 1)).det := by
    rw [← he, ← det_updateCol_smul]
    have ht : Pi.single h (∑ i, w i) = (∑ i, w i) • Pi.single h 1 := by
      ext k
      by_cases e : k = h <;> simp [e]
    exact congrArg det (congrArg (updateCol (M w) h) ht)
  rw [hr,adjugate_apply, ← he (Pi.single h 1)]
  congr 1
  rw [← det_transpose,← det_transpose (N _)]
  apply det_row_shifts h (fun i => if i = h then 0 else w i)
  · intro i
    funext j
    by_cases hi : i = h <;> by_cases hj : j = h <;>
      simp [M,N,updateRow_apply,Pi.single_apply,hi,hj]
  simp

theorem det_rank_one (h : V) (u v : V → ℝ) (hu : ∑ i, u i = 1)
    (ha : A.IsHermitian) (hz : ∀ i, ∑ j, A i j = 0) :
    (A + vecMulVec u v).det = (∑ i, v i) * A.adjugate h h := by
  let M := A + vecMulVec u v
  have hv : (∑ i, (1:ℝ) • M i) = v := by
    funext j
    rw [Finset.sum_apply (M := fun _ : V => ℝ) j univ (fun i => (1:ℝ) • M i)]
    simp only [one_smul,M,Matrix.add_apply,vecMulVec_apply,
      sum_add_distrib,← sum_mul,hu,one_mul]
    have he : (∑ i, A i j) = ∑ i, A j i := sum_congr rfl fun i _ => ha.apply j i
    rw [he,hz,zero_add]
  have ht := det_updateRow_sum M h (fun _ => (1:ℝ))
  rw [hv,one_smul] at ht
  change M.det = _
  rw [← ht, ← update_weighted h _ hz]
  apply det_row_shifts h (fun i => if i = h then 0 else u i)
  · intro i
    funext j
    by_cases hi : i = h <;>
      simp [M,updateRow_apply,hi,vecMulVec_apply]
  simp

end TreeCounts
