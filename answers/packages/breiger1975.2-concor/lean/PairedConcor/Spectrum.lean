module

public import PairedConcor.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Matrix
noncomputable section

namespace PairedConcor

variable {D I : Type} [Fintype D] [Fintype I] {R : Matrix I I ℝ}

omit [Fintype I] in
lemma cross_comm (X : Matrix D I ℝ) (i j : I) : cross X i j = cross X j i := by
  unfold cross
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype I] in
lemma mass_eq (X : Matrix D I ℝ) (i : I) : mass X i = ∑ k, (X k i) ^ 2 := by
  simp [mass, cross, sq]

omit [Fintype I] in
lemma cosine_corr {X : Matrix D I ℝ} (h : ∀ i, 0 < mass X i) : Corr (cosine X) := by
  let Z := Matrix.of fun k i => X k i / √(mass X i)
  have he : cosine X = Zᴴ * Z := by
    ext i j
    simp only [cosine, Matrix.of_apply, cross, sum_div, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial, Z, div_mul_div_comm]
  refine ⟨he.symm ▸ Matrix.posSemidef_conjTranspose_mul_self Z, fun i => ?_⟩
  change mass X i / (√(mass X i) * √(mass X i)) = 1
  rw [Real.mul_self_sqrt (h i).le, div_self (h i).ne']

omit [Fintype I] in
lemma Corr.symm (h : Corr R) (i j : I) : R i j = R j i := by
  simpa using h.1.1.apply j i

lemma Corr.one_le (h : Corr R) (i : I) : 1 ≤ mass R i := by
  rw [mass_eq]
  simpa [h.2 i] using
    (single_le_sum (f := fun k => R k i ^ 2) (fun k _ => sq_nonneg (R k i)) (mem_univ i))

lemma Corr.pos (h : Corr R) (i : I) : 0 < mass R i := zero_lt_one.trans_le (h.one_le i)

lemma Corr.cos (h : Corr R) : Corr (cosine R) := cosine_corr h.pos

lemma Corr.iter (h : Corr R) (t : ℕ) : Corr (cosine^[t] R) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.cos

/-- Coordinates in an orthogonal eigenbasis, with rows scaled by square roots
of the eigenvalues. -/
structure Resolution (R : Matrix I I ℝ) where
  X : Matrix I I ℝ
  lam : I → ℝ
  gram : ∀ i j, R i j = cross X i j
  norm : ∀ l, ∑ i, X l i ^ 2 = lam l
  eig : ∀ l i, ∑ j, X l j * R j i = lam l * X l i

lemma Corr.resolve (h : Corr R) : Nonempty (Resolution R) := by
  classical
  let U : Matrix I I ℝ := h.1.1.eigenvectorUnitary
  let d := h.1.1.eigenvalues
  have nn : ∀ l, 0 ≤ d l := h.1.eigenvalues_nonneg
  have spec : R = U * Matrix.diagonal d * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      h.1.1.spectral_theorem
  have ortho : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.1.1.eigenvectorUnitary
  have eig : Uᴴ * R = Matrix.diagonal d * Uᴴ := by
    conv => lhs; rw [spec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ortho, Matrix.one_mul]
  refine ⟨⟨Matrix.of fun l i => √(d l) * U i l, d, ?_, ?_, ?_⟩⟩
  · intro i j
    have he := congrArg (fun (A : Matrix I I ℝ) => A i j) spec
    change R i j = (U * Matrix.diagonal d * Uᴴ) i j at he
    rw [Matrix.mul_apply] at he
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      star_trivial] at he
    rw [he]
    unfold cross
    apply sum_congr rfl
    intro l _
    simp only [Matrix.of_apply]
    linear_combination - (U i l * U j l) * Real.sq_sqrt (nn l)
  · intro l
    have he := congrArg (fun (A : Matrix I I ℝ) => A l l) ortho
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.one_apply_eq] at he
    simp only [Matrix.of_apply, mul_pow, Real.sq_sqrt (nn l), ← mul_sum]
    simp only [sq, he, mul_one]
  · intro l i
    have he := congrArg (fun (A : Matrix I I ℝ) => A l i) eig
    change (Uᴴ * R) l i = (Matrix.diagonal d * Uᴴ) l i at he
    rw [Matrix.diagonal_mul] at he
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial] at he
    simp only [Matrix.of_apply, mul_assoc, ← mul_sum, he]
    ring

namespace Resolution

variable (d : Resolution R)

lemma unit (h : Corr R) (i : I) : ∑ l, d.X l i ^ 2 = 1 := by
  rw [← mass_eq]
  exact (d.gram i i).symm.trans (h.2 i)

lemma nonneg (l : I) : 0 ≤ d.lam l := by
  rw [← d.norm]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma bounded (h : Corr R) (l : I) : d.lam l ≤ Fintype.card I := by
  rw [← d.norm]
  calc
    _ ≤ ∑ _ : I, (1 : ℝ) := sum_le_sum fun i _ => by
      rw [← d.unit h i]
      exact single_le_sum (f := fun k => d.X k i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ l)
    _ = _ := by simp

lemma cross_eq (i j : I) : cross R i j = ∑ l, d.lam l * d.X l i * d.X l j := by
  calc
    _ = ∑ k, (∑ l, d.X l i * d.X l k) * R k j := by
      unfold cross
      exact sum_congr rfl fun k _ => by rw [d.gram k i, cross_comm]; rfl
    _ = ∑ l, d.X l i * (∑ k, d.X l k * R k j) := by
      simp only [sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ = _ := sum_congr rfl fun l _ => by rw [d.eig]; ring

lemma mean (i : I) : mass R i = ∑ l, d.lam l * d.X l i ^ 2 := by
  simp only [mass, d.cross_eq, sq, mul_assoc]

lemma potential : energy R = ∑ l, d.lam l ^ 2 := by
  simp only [energy, d.mean]
  rw [sum_comm]
  simp only [← mul_sum, d.norm]
  simp only [sq]

/-- Frame coordinates for the next normalized Gram matrix. -/
def next : Matrix I I ℝ :=
  Matrix.of fun l i => √(d.lam l) * d.X l i / √(mass R i)

lemma next_gram (i j : I) : cosine R i j = cross d.next i j := by
  simp only [cosine, Matrix.of_apply, d.cross_eq, sum_div]
  simp only [cross, next, Matrix.of_apply, div_mul_div_comm]
  apply sum_congr rfl
  intro l _
  congr 1
  linear_combination -(d.X l i * d.X l j) * Real.sq_sqrt (d.nonneg l)

/-- Variance in the spectral weights of a column. -/
def variance (i : I) : ℝ := ∑ l, (d.lam l - mass R i) ^ 2 * d.X l i ^ 2

def total : ℝ := ∑ i, d.variance i

lemma variance_nonneg (i : I) : 0 ≤ d.variance i :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma total_nonneg : 0 ≤ d.total := sum_nonneg fun i _ => d.variance_nonneg i

lemma variance_le (i : I) : d.variance i ≤ d.total :=
  single_le_sum (fun j _ => d.variance_nonneg j) (mem_univ i)

lemma residual (h : Corr R) (i j : I) :
    (cross R i j - mass R i * R i j) ^ 2 ≤ d.variance i := by
  have he : cross R i j - mass R i * R i j =
      ∑ l, ((d.lam l - mass R i) * d.X l i) * d.X l j := by
    rw [d.cross_eq, d.gram i j, cross, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  simpa only [d.unit h j, mul_one, mul_pow, variance] using
    sum_mul_sq_le_sq_mul_sq univ (fun l => (d.lam l - mass R i) * d.X l i)
      (fun l => d.X l j)

end Resolution

lemma Corr.sq_le (h : Corr R) (i j : I) : R i j ^ 2 ≤ 1 := by
  obtain ⟨d⟩ := h.resolve
  rw [d.gram i j, cross]
  simpa only [d.unit h i, d.unit h j, mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun l => d.X l i) (fun l => d.X l j)

lemma Corr.mass_le (h : Corr R) (i : I) : mass R i ≤ Fintype.card I := by
  rw [mass_eq]
  simpa using (sum_le_sum (s := univ) (fun k _ => h.sq_le k i))

lemma Corr.energy_le (h : Corr R) : energy R ≤ (Fintype.card I : ℝ) ^ 2 := by
  simpa [energy, sq] using (sum_le_sum (s := univ) (fun i _ => h.mass_le i))

end PairedConcor
