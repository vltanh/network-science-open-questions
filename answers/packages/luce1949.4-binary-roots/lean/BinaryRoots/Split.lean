module

public import BinaryRoots.Powers
import Mathlib.Tactic.Linarith

public section

open Matrix

namespace BinaryRoots

variable {V : Type*} {X S N B : Matrix V V ℝ}

private noncomputable def reciprocal (X : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => X i j * X j i

private lemma reciprocal_symm (X : Matrix V V ℝ) : (reciprocal X)ᵀ = reciprocal X :=
  Matrix.ext fun i j => mul_comm (X j i) (X i j)

private lemma reciprocal_binary (hX : Binary X) : Binary (reciprocal X) := by
  constructor
  · intro i j
    rcases hX.1 i j with a|a <;> rcases hX.1 j i with b|b <;> simp [reciprocal, a, b]
  · intro i
    simp [reciprocal, hX.2]

private lemma remainder_binary (hX : Binary X) : Binary (X - reciprocal X) := by
  constructor
  · intro i j
    rcases hX.1 i j with a|a <;> rcases hX.1 j i with b|b <;> simp [reciprocal, a, b]
  · intro i
    simp [reciprocal, hX.2]

variable [Fintype V]

private noncomputable def total (X : Matrix V V ℝ) : ℝ := ∑ i, ∑ j, X i j

private lemma total_add (X Y : Matrix V V ℝ) : total (X + Y) = total X + total Y := by
  simp [total, Finset.sum_add_distrib]

private lemma total_square (hS : Sᵀ = S) :
    total (S * S) = ∑ k, (∑ i, S k i) ^ 2 := by
  simp only [total, Matrix.mul_apply]
  calc
    _ = ∑ i, ∑ k, ∑ j, S i k * S k j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, S i k * S k j := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hs : ∀ i, S i k = S k i := fun i => congrArg (fun A => A k i) hS
      simp only [hs, sq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm

private lemma product_nonneg (hX : Binary X) (hN : Binary N) (i j : V) :
    0 ≤ (X * N) i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hX.nonneg i k) (hN.nonneg k j)

private lemma total_nonneg (hX : Binary X) (hN : Binary N) : 0 ≤ total (X * N) :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => product_nonneg hX hN i j

private lemma total_zero (hX : Binary X) (hN : Binary N) (h : total (X * N) = 0) :
    X * N = 0 := by
  have hp := product_nonneg hX hN
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => Finset.sum_nonneg (s := Finset.univ) fun j _ => hp i j)).mp h
  exact Matrix.ext fun i j =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp i j)).mp (hz i (by simp)) j (by simp)

private lemma product_entry_zero (hX : Binary X) (hN : Binary N) (h : X * N = 0)
    (i k j : V) : X i k * N k j = 0 := by
  have hz : ∑ k, X i k * N k j = 0 := congrArg (fun A => A i j) h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hX.nonneg i k) (hN.nonneg k j))).mp hz k (by simp)

private lemma excess_parts (X : Matrix V V ℝ) :
    excess (X * X) = total (reciprocal X * (X - reciprocal X)) +
      total ((X - reciprocal X) * reciprocal X) + total ((X - reciprocal X) * (X - reciprocal X)) := by
  have hs : ∑ i, ((X * X) i i) ^ 2 = total (reciprocal X * reciprocal X) :=
    (total_square (reciprocal_symm X)).symm
  have e : X = reciprocal X + (X - reciprocal X) := by rw [add_comm, sub_add_cancel]
  change total (X * X) - _ = _
  rw [hs, congrArg (fun A => total (A * A)) e]
  simp only [Matrix.add_mul, Matrix.mul_add, total_add]
  linarith

/-- The reciprocal adjacency matrix contributes the sum of squared diagonal entries. -/
theorem excess_nonnegative (hX : Binary X) (hx : X * X = B) : 0 ≤ excess B := by
  rw [← hx, excess_parts]
  have hs := reciprocal_binary hX
  have hn := remainder_binary hX
  exact add_nonneg (add_nonneg (total_nonneg hs hn) (total_nonneg hn hs))
    (total_nonneg hn hn)

private lemma split_of_tight (hX : Binary X) (hx : X * X = B) (hg : excess B = 0) :
    ∃ S N, Binary S ∧ Sᵀ = S ∧ S * S = B ∧ Fringe B N ∧ X = S + N := by
  let S := reciprocal X
  let N := X - S
  have hs : Binary S := reciprocal_binary hX
  have hn : Binary N := remainder_binary hX
  have hsum : total (S * N) + total (N * S) + total (N * N) = 0 :=
    (excess_parts X).symm.trans (hx ▸ hg : excess (X * X) = 0)
  have h₁ := total_nonneg hs hn
  have h₂ := total_nonneg hn hs
  have h₃ := total_nonneg hn hn
  have hsn : S * N = 0 := total_zero hs hn (by linarith)
  have hns : N * S = 0 := total_zero hn hs (by linarith)
  have hnn : N * N = 0 := total_zero hn hn (by linarith)
  have he : X = S + N := by simp [N]
  have hb : S * S = B := by
    rw [he, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hsn, hns, hnn] at hx
    simpa using hx
  refine ⟨S, N, hs, reciprocal_symm X, hb, ⟨hn, hnn, ?_⟩, he⟩
  intro i j hij
  rw [← hb, Matrix.mul_apply, Matrix.mul_apply]
  constructor
  · refine Finset.sum_eq_zero fun k _ => ?_
    have e := (mul_eq_zero.mp (product_entry_zero hs hn hsn k i j)).resolve_right hij
    rw [e, mul_zero]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have e := (mul_eq_zero.mp (product_entry_zero hn hs hns i j k)).resolve_left hij
    rw [e, zero_mul]

lemma degree_of_symmetric (hS : Binary S) (hs : Sᵀ = S) (hb : S * S = B) :
    S *ᵥ 1 = B.diag := by
  ext i
  rw [← hb, Matrix.mulVec, Matrix.diag_apply, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : S k i = S i k := congrArg (fun A => A i k) hs
  rcases hS.1 i k with h|h <;> simp [e, h]

lemma symmetric_excess (hS : Binary S) (hs : Sᵀ = S) (hb : S * S = B) :
    excess B = 0 := by
  have hd := degree_of_symmetric hS hs hb
  change total B - ∑ i, B.diag i ^ 2 = 0
  rw [← hd, ← hb, total_square hs]
  simp [Matrix.mulVec, dotProduct]

private lemma row_zero (hS : Binary S) (hs : Sᵀ = S) (hb : S * S = B)
    {i : V} (hi : B i i = 0) (j : V) : S i j = 0 := by
  have hz := congrFun (degree_of_symmetric hS hs hb) i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.diag_apply, hi] at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hS.nonneg i k)).mp hz j (by simp)

private lemma join_of_fringe (hS : Binary S) (hs : Sᵀ = S) (hb : S * S = B)
    (hn : Fringe B N) : Binary (S + N) ∧ (S + N) * (S + N) = B := by
  have hns : N * S = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases e : N i k = 0
    · rw [e, zero_mul]
    rw [row_zero hS hs hb (hn.2.2 i k e).2 j, mul_zero]
  have hsn : S * N = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases e : N k j = 0
    · rw [e, mul_zero]
    have t : S i k = S k i := congrArg (fun A => A k i) hs
    rw [t, row_zero hS hs hb (hn.2.2 k j e).1 i, zero_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    by_cases e : N i j = 0
    · simpa [e] using (hS.1 i j)
    simp [row_zero hS hs hb (hn.2.2 i j e).1 j, (hn.1.1 i j).resolve_left e]
  · intro i
    simp [hS.2, hn.1.2]
  · simp [Matrix.add_mul, Matrix.mul_add, hsn, hns, hb, hn.2.1]

/-- The directed roots at equality are exactly the symmetric roots with an independent fringe. -/
theorem tight_square (X B : Matrix V V ℝ) :
    (Binary X ∧ X * X = B ∧ excess B = 0) ↔
    ∃ S N, Binary S ∧ Sᵀ = S ∧ S * S = B ∧ Fringe B N ∧ X = S + N := by
  constructor
  · rintro ⟨hX, hx, hg⟩
    exact split_of_tight hX hx hg
  · rintro ⟨S, N, hS, hs, hb, hn, rfl⟩
    obtain ⟨hu, hv⟩ := join_of_fringe hS hs hb hn
    exact ⟨hu, hv, symmetric_excess hS hs hb⟩

/-- The zero labels and their complement determine both summands of the split. -/
theorem unique_split {S N T M : Matrix V V ℝ}
    (hS : Binary S) (hs : Sᵀ = S) (ha : S * S = B) (hn : Fringe B N)
    (hT : Binary T) (ht : Tᵀ = T) (hb : T * T = B) (hm : Fringe B M)
    (he : S + N = T + M) : S = T ∧ N = M := by
  have h : S = T := by
    ext i j
    by_cases hi : B i i = 0
    · rw [row_zero hS hs ha hi, row_zero hT ht hb hi]
    have h₁ : N i j = 0 := by_contra fun h => hi (hn.2.2 i j h).1
    have h₂ : M i j = 0 := by_contra fun h => hi (hm.2.2 i j h).1
    simpa [h₁, h₂] using congrArg (fun A => A i j) he
  rw [h] at he
  exact ⟨h, add_left_cancel he⟩

theorem forced_symmetry (hX : Binary X) (hx : X * X = B)
    (hg : excess B = 0) (hf : FewZeros B) : Xᵀ = X := by
  obtain ⟨S, N, _, hs, _, hn, rfl⟩ := split_of_tight hX hx hg
  have he : N = 0 := by
    ext i j
    by_contra hij
    obtain ⟨hi, hj⟩ := hn.2.2 i j hij
    exact hij (hf i j hi hj ▸ hn.1.2 i)
  rw [he, add_zero, hs]

/-- A pair of zero labels permits insertion of a single directed edge. -/
theorem uniqueness_reduction (hX : Binary X) (hx : X * X = B) (hg : excess B = 0) :
    (∀ Y, Binary Y → Y * Y = B → Y = X) ↔
    FewZeros B ∧ ∀ Y Z, Binary Y → Binary Z → Yᵀ = Y → Zᵀ = Z →
      Y * Y = B → Z * Z = B → Y = Z := by
  classical
  constructor
  · intro hu
    refine ⟨?_, fun Y Z hY hZ _ _ hy hz => (hu Y hY hy).trans (hu Z hZ hz).symm⟩
    intro i j hi hj
    by_contra hij
    obtain ⟨S, _, hS, hs, hb, _, _⟩ := split_of_tight hX hx hg
    let N : Matrix V V ℝ := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
    have hn : Fringe B N := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro a b
        simp only [N, Matrix.of_apply]
        split <;> simp
      · intro a
        simp [N]
        exact fun ha => ha ▸ hij
      · ext a b
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases e : k = i
        · simp [N, e, hij]
        simp [N, e]
      · intro a b hab
        simp only [N, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
          imp_false, not_not] at hab
        rw [hab.1, hab.2]
        exact ⟨hi, hj⟩
    obtain ⟨hu₁, hu₂⟩ := join_of_fringe hS hs hb hn
    have e : S + N = S := (hu _ hu₁ hu₂).trans (hu _ hS hb).symm
    have := congrArg (fun A => A i j) e
    simp [N] at this
  · rintro ⟨hf, hu⟩ Y hY hy
    exact hu Y X hY hX (forced_symmetry hY hy hg hf) (forced_symmetry hX hx hg hf) hy hx

end BinaryRoots
