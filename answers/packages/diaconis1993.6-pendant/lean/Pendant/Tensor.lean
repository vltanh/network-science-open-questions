module

public import Pendant.Incidence

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant
namespace Tensor

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Weighted sum over insertions at the vacant sites of B. -/
def contract (u : V → ℝ) (f : Finset V → ℝ) (B : Finset V) :=
  ∑ i ∈ Bᶜ, u i * f (insert i B)

/-- The counting adjoint sums over the deletions from A. -/
def expand (u : V → ℝ) (h : Finset V → ℝ) (A : Finset V) :=
  ∑ i ∈ A, u i * h (A.erase i)

lemma adjoint (k : ℕ) (u : V → ℝ) (f h : Finset V → ℝ) :
    (∑ B ∈ layer V k, h B * contract u f B) =
      ∑ A ∈ layer V (k+1), expand u h A * f A := by
  simp only [contract, expand, mul_sum, sum_mul]
  rw [mark_sum k (fun B i => h B * (u i * f (insert i B)))]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro i hi
  rw [insert_erase hi]
  ring

lemma centered (k : ℕ) (u : V → ℝ) (f : Finset V → ℝ)
    (hc : ∑ A ∈ layer V (k+1), (∏ i ∈ A, u i) * f A = 0) :
    ∑ B ∈ layer V k, (∏ i ∈ B, u i) * contract u f B = 0 := by
  let h := fun A : Finset V => ∏ i ∈ A, u i
  have scale (A : Finset V) (ha : A ∈ layer V (k+1)) :
      expand u h A = ((k:ℝ)+1) * h A := by
    rw [expand, sum_congr (g := fun _ => h A) rfl (fun _ hi => mul_prod_erase A u hi),
      sum_const, nsmul_eq_mul, mem_layer.mp ha, Nat.cast_succ]
  rw [adjoint k u f h, sum_congr rfl (fun A ha =>
    show expand u h A * f A = ((k:ℝ)+1) * (h A * f A) by rw [scale A ha,mul_assoc]),
    ← mul_sum, show (∑ A ∈ layer V (k+1), h A * f A) = 0 from hc, mul_zero]

private lemma contractExpand (u : V → ℝ) (h : Finset V → ℝ) (B : Finset V) :
    contract u (expand u h) B = (∑ i ∈ Bᶜ, u i^2) * h B +
      ∑ i ∈ Bᶜ, ∑ j ∈ B, u i * u j * h (insert i (B.erase j)) := by
  rw [contract, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have no := mem_compl.mp hi
  rw [expand, sum_insert no, erase_insert no, mul_add, mul_sum, sq, ← mul_assoc]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [erase_insert_of_ne (show i ≠ j from fun e => no (e ▸ hj)), mul_assoc]

private lemma expandContract (u : V → ℝ) (h : Finset V → ℝ) (B : Finset V) :
    expand u (contract u h) B = (∑ j ∈ B, u j^2) * h B +
      ∑ i ∈ Bᶜ, ∑ j ∈ B, u i * u j * h (insert i (B.erase j)) := by
  rw [expand, sum_mul, sum_comm (s := Bᶜ), ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have c : (B.erase j)ᶜ = insert j Bᶜ := by
    ext i
    by_cases e : i = j <;> simp [e]
  rw [contract,c,sum_insert (by simpa using hj), insert_erase hj,
    mul_add, mul_sum, sq, ← mul_assoc]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- The off-diagonal terms agree for the two orders of contraction and expansion. -/
lemma commutation (u : V → ℝ) (hu : ∑ i, u i^2 = 1) (h : Finset V → ℝ) (B : Finset V) :
    contract u (expand u h) B =
      (1 - 2 * ∑ i ∈ B, u i^2) * h B + expand u (contract u h) B := by
  rw [contractExpand, expandContract]
  have t := sum_add_sum_compl B (fun i => u i^2)
  rw [hu] at t
  linarith only [congrArg (fun z => z * h B) t]

lemma expansionBound (k : ℕ) (u : V → ℝ) (hu : ∑ i, u i^2 = 1) (h : Finset V → ℝ) :
    (∑ A ∈ layer V (k+2), expand u h A^2) ≤
      (∑ B ∈ layer V (k+1), h B^2) + ∑ C ∈ layer V k, contract u h C^2 := by
  simp only [sq]
  rw [← adjoint (k+1) u (expand u h) h, adjoint k u h (contract u h), ← sum_add_distrib]
  apply sum_le_sum
  intro B _
  rw [commutation u hu]
  have t : 0 ≤ ∑ i ∈ B, u i^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [mul_nonneg t (sq_nonneg (h B))]

private lemma scalar {X Y Z c : ℝ} (hx : 0 ≤ X) (hc : 0 ≤ c)
    (hu : Z ≤ c*Y) (hd : Y^2 ≤ Z*X) : Y ≤ c*X := by
  by_contra! h
  have p := (mul_nonneg hc hx).trans_lt h
  linarith only [mul_lt_mul_of_pos_right h p,mul_le_mul_of_nonneg_right hu hx,hd]

lemma centeredBound (u : V → ℝ) (hu : ∑ i, u i^2 = 1) (k : ℕ) (f : Finset V → ℝ)
    (hc : ∑ A ∈ layer V (k+1), (∏ i ∈ A, u i) * f A = 0) :
    (∑ B ∈ layer V k, contract u f B^2) ≤ (k:ℝ) * ∑ A ∈ layer V (k+1), f A^2 := by
  induction k generalizing f with
  | zero =>
    have b := centered 0 u f hc
    simp [layer] at b
    simp [layer,b]
  | succ k ih =>
    have t := ih (contract u f) (centered (k+1) u f hc)
    have up := expansionBound k u hu (contract u f)
    have d := sum_mul_sq_le_sq_mul_sq (layer V (k+2)) (expand u (contract u f)) f
    rw [← adjoint (k+1) u f (contract u f)] at d
    simp only [← sq] at d
    apply scalar (sum_nonneg fun _ _ => sq_nonneg _) (by positivity) _ d
    rw [Nat.cast_succ]
    linarith only [t,up]

end Tensor

/-- On functions orthogonal to the product of the entries of the unit vector u,
weighted contraction has squared norm at most r minus one. See `lem:tensor`. -/
theorem tensor {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (u : V → ℝ) (f : Finset V → ℝ) (hr : 0 < r) (hu : ∑ i, u i^2 = 1)
    (hc : ∑ A ∈ layer V r, (∏ i ∈ A, u i) * f A = 0) :
    (∑ B ∈ layer V (r-1), (∑ i ∈ Bᶜ, u i * f (insert i B))^2) ≤
      ((r:ℝ)-1) * ∑ A ∈ layer V r, f A^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
  exact Tensor.centeredBound u hu k f hc

end Pendant
