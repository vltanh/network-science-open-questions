module

public import DiameterThree.Kernel
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section
open Finset Matrix
open scoped Classical
noncomputable section

namespace DiameterThree.Compress

variable {V : Type} [Fintype V]

/-- A projection onto a subspace of a coordinate block. -/
structure Block (I : Finset V) (P : Kernel V) : Prop where
  sym : Pᵀ = P
  idem : P*P=P
  upper : ∀ z : V → ℝ, z ⬝ᵥ P *ᵥ z ≤ ∑ i ∈ I, (z i)^2

variable {I : Finset V} {P : Kernel V}

lemma Block.form (h : Block I P) (z : V → ℝ) :
    z ⬝ᵥ P *ᵥ z = (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := by
  rw [← flipDot h.sym, mulVec_mulVec, h.idem]

lemma Block.nonneg (h : Block I P) (z : V → ℝ) :
    0 ≤ z ⬝ᵥ P *ᵥ z := by
  rw [h.form, dotProduct]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma Block.diag (h : Block I P) (i : V) :
    0 ≤ P i i ∧ P i i ≤ if i ∈ I then 1 else 0 := by
  let z : V → ℝ := Pi.single i 1
  have a : z ⬝ᵥ P *ᵥ z = P i i := by simp [z]
  rw [← a]
  refine ⟨h.nonneg _, (h.upper _).trans ?_⟩
  simp [z,Pi.single_apply,ite_pow]

lemma coordinate (I : Finset V) :
    ∃ P : Kernel V, Block I P ∧ P.trace = (I.card:ℝ) := by
  let P : Kernel V := diagonal fun i => if i ∈ I then 1 else 0
  refine ⟨P,⟨by simp [P],?_,?_⟩,?_⟩
  · ext i j
    by_cases v : i = j <;> simp [P,v]
  · intro z
    simp [P,mulVec_diagonal,dotProduct,sq]
  · simp [P, trace_diagonal]

private lemma rankDrop (h : Block I P) (z : V → ℝ) :
    ∃ Q : Kernel V, Block I Q ∧ P.trace ≤ Q.trace + 1 ∧ Q *ᵥ z = 0 ∧
      ∀ y, P *ᵥ y = 0 → Q *ᵥ y = 0 := by
  let u := P *ᵥ z
  let t := u ⬝ᵥ u
  have hpu : P *ᵥ u = u := by simp only [u,mulVec_mulVec,h.idem]
  have hup : u ᵥ* P = u := by rw [← mulVec_transpose,h.sym,hpu]
  have huz : u ⬝ᵥ z = t := by rw [dotProduct_comm, show u = P *ᵥ z from rfl, h.form]
  by_cases hu : u = 0
  · exact ⟨P,h,by linarith,hu,fun _ a => a⟩
  have ht : 0 < t := by
    have : 0 ≤ t := sum_nonneg fun _ _ => mul_self_nonneg _
    exact lt_of_le_of_ne this (fun e => hu (dotProduct_self_eq_zero.mp e.symm))
  let B := vecMulVec u u
  let Q := P - t⁻¹ • B
  have bs : Bᵀ = B := by ext i j; simp [B,vecMulVec_apply,mul_comm]
  have pb : P * B = B := by rw [show B = vecMulVec u u from rfl, mul_vecMulVec,hpu]
  have bp : B * P = B := by rw [show B = vecMulVec u u from rfl, vecMulVec_mul,hup]
  have bb : B * B = t • B := by rw [show B = vecMulVec u u from rfl,
    vecMulVec_mul_vecMulVec,vecMulVec_smul]
  have qi (y : V → ℝ) : Q *ᵥ y = P *ᵥ y - (t⁻¹ * (u ⬝ᵥ y)) • u := by
    rw [show Q = P - t⁻¹ • vecMulVec u u from rfl,sub_mulVec,smul_mulVec,
      vecMulVec_mulVec,mul_smul,op_smul_eq_smul]
  refine ⟨Q,⟨by simp [Q,h.sym,bs],?_,?_⟩,?_,?_,?_⟩
  · simp only [Q,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,h.idem,bp,pb,bb,
      smul_smul,inv_mul_cancel₀ ht.ne',one_smul,sub_self,sub_zero]
  · intro y
    rw [qi,dotProduct_sub,dotProduct_smul,dotProduct_comm y u,smul_eq_mul,mul_assoc]
    exact (sub_le_self _ (mul_nonneg (inv_nonneg.mpr ht.le) (mul_self_nonneg _))).trans (h.upper _)
  · simp [Q,trace_sub,trace_smul,B,trace_vecMulVec,← show t = u ⬝ᵥ u from rfl,
      inv_mul_cancel₀ ht.ne']
  · rw [qi,huz,inv_mul_cancel₀ ht.ne',one_smul,show P *ᵥ z = u from rfl,sub_self]
  · intro y a
    have b : u ⬝ᵥ y = 0 := by rw [show u = P *ᵥ z from rfl, ← flipDot h.sym,a,dotProduct_zero]
    rw [qi,a,b,mul_zero,zero_smul,sub_zero]

/-- Deleting each forbidden direction costs at most one unit of trace. -/
lemma avoid (I : Finset V) (Y : Finset (V → ℝ)) :
    ∃ P : Kernel V, Block I P ∧ I.card ≤ P.trace + Y.card ∧ ∀ y ∈ Y, P *ᵥ y = 0 := by
  induction Y using Finset.induction_on with
  | empty =>
    obtain ⟨P,h,a⟩ := coordinate I
    exact ⟨P,h,by simp [a],by simp⟩
  | @insert z Y hz ih =>
    obtain ⟨P,h,a,b⟩ := ih
    obtain ⟨Q,g,t,e,k⟩ := rankDrop h z
    refine ⟨Q,g,?_,?_⟩
    · rw [card_insert_of_notMem hz,Nat.cast_add,Nat.cast_one]; linarith
    · intro y hy
      rcases mem_insert.mp hy with rfl|u
      · exact e
      exact k _ (b _ u)

end DiameterThree.Compress
