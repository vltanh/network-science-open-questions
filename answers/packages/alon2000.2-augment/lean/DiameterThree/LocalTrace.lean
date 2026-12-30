module

public import DiameterThree.Projection

@[expose] public section
open Finset Matrix
open scoped Classical
noncomputable section

namespace DiameterThree.Compress

variable {V : Type} [Fintype V]

/-- Total positive excess in a row of a matrix counting walks. -/
def surplus (B : Kernel V) (v : V) := ∑ w, max (B v w-1) 0

lemma surplus_nonneg (B : Kernel V) (v : V) : 0 ≤ surplus B v :=
  sum_nonneg fun _ _ => le_max_right _ _

variable {I T : Finset V} {P B U Z : Kernel V}

lemma trace_diagonal_form (B U P : Kernel V) (p : V → ℝ)
    (hd : Uᵀ * B * U = diagonal p) :
    ∑ i, P i i * p i = trace (B * (U * P * Uᵀ)) := by
  rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,hd]
  simp [Matrix.trace,mul_comm]

lemma trace_squares (Z P : Kernel V) (r : V → ℝ)
    (hd : Zᵀ * Z = diagonal r) :
    ∑ i, P i i * r i = ∑ v, Z v ⬝ᵥ P *ᵥ Z v := by
  have a : ∑ i, P i i * r i = trace (Z * P * Zᵀ) := by
    rw [trace_mul_cycle,hd]
    simp [Matrix.trace,mul_comm]
  rw [a, Matrix.trace]
  simp [mul_mul_apply]

private lemma form_bound (h : Block I P) (x y : V → ℝ) :
    |y ⬝ᵥ P *ᵥ x| ≤ ((∑ i ∈ I, x i ^ 2) + (∑ i ∈ I, y i ^ 2))/2 := by
  have a := h.nonneg (x+y)
  have b := h.nonneg (x-y)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, exchange h.sym x y] at a b
  exact abs_le.mpr ⟨by linarith [h.upper x,h.upper y],by linarith [h.upper x,h.upper y]⟩

lemma sum_with_support (T : Finset V) (f : V → ℝ) (hz : ∀ i ∉ T, f i = 0) :
    ∑ i, f i = ∑ i ∈ T, f i :=
  (sum_subset (subset_univ _) fun i _ hi => hz i hi).symm

private lemma onSupport (T : Finset V) (U P B : Kernel V)
    (h : Block I P) (hz : ∀ i ∉ T, P *ᵥ U i = 0)
    (hc : P *ᵥ (Uᵀ *ᵥ 1) = 0) :
    trace (B * (U * P * Uᵀ)) =
      ∑ i ∈ T, ∑ j ∈ T, (B i j - 1) * (U j ⬝ᵥ P *ᵥ U i) := by
  let K := U * P * Uᵀ
  have zero : K *ᵥ 1 = 0 := by
    simp only [K, ← mulVec_mulVec, hc, mulVec_zero]
  have ent (i j : V) : K j i = U j ⬝ᵥ P *ᵥ U i := by simp [K,mul_mul_apply]
  have col (i : V) : ∑ j, K j i = 0 := by
    have sym : Kᵀ = K := by simp [K, h.sym,Matrix.mul_assoc]
    have a := congrFun (show Kᵀ *ᵥ 1 = 0 by rw [sym,zero]) i
    simpa [mulVec,dotProduct] using a
  change (B * K).trace = _
  unfold Matrix.trace
  rw [sum_with_support T _ (by
    intro i hi
    simp [Matrix.diag_apply,Matrix.mul_apply,ent,hz i hi])]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  calc
    _ = ∑ j, (B i j-1)*K j i := by simp [sub_mul,sum_sub_distrib,col]
    _ = _ := by
      rw [sum_with_support T _ (by
        intro j hj
        rw [ent,exchange h.sym,hz j hj,dotProduct_zero,mul_zero])]
      simp only [ent]

lemma trace_control (h : Block I P) (hs : Bᵀ = B)
    (hp : ∀ i ∈ T, ∀ j ∈ T, 1 ≤ B i j)
    (hz : ∀ i ∉ T, P *ᵥ U i = 0) (hc : P *ᵥ (Uᵀ *ᵥ 1) = 0) :
    |trace (B * (U * P * Uᵀ))| ≤ ∑ i ∈ T, surplus B i * (∑ k ∈ I, (U i k)^2) := by
  let L := fun i => ∑ k ∈ I, (U i k)^2
  let f := fun i j => (B i j-1)*L i
  have r : ∑ i ∈ T, ∑ j ∈ T, f i j ≤ ∑ i ∈ T, surplus B i * L i := by
    refine sum_le_sum fun i _ => ?_
    simp only [f, ← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    exact (sum_le_sum fun j _ => le_max_left (B i j-1) (0:ℝ)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _)
  rw [onSupport T U P B h hz hc]
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (f i j + f j i) / 2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hp i hi j hj))]
      apply (mul_le_mul_of_nonneg_left (form_bound h (U i) (U j))
        (sub_nonneg.mpr (hp i hi j hj))).trans
      have sym : B j i = B i j := congrArg (fun A : Kernel V => A i j) hs
      unfold f L
      rw [sym]
      exact le_of_eq (by ring)
    _ = ∑ i ∈ T, ∑ j ∈ T, f i j := by
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
      rw [sum_comm (f := fun i j => f j i)]
      ring
    _ ≤ _ := r

end DiameterThree.Compress
