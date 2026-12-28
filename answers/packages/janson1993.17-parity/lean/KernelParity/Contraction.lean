module

public import KernelParity.Anchors

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace KernelParity


variable {n : ℕ}

def rowFactor (G : Graph n) (i : Fin n) : ℚ :=
  ∏ j, ((G i j).factorial : ℚ)

lemma row_new (G : Graph n) (x : Fin n) (y : Fin (n+1)) :
    rowFactor (expand G x y) y = rowFactor G x := by
  unfold rowFactor
  rw [Fin.prod_univ_succAbove _ y]
  simp

lemma row_old (G : Graph n) (x i : Fin n) (y : Fin (n+1)) :
    rowFactor (expand G x y) (y.succAbove i) = if i = x then 1 else rowFactor G i := by
  unfold rowFactor
  rw [Fin.prod_univ_succAbove _ y]
  by_cases h : i = x <;> simp [h]

/-- Insertion preserves the compensation factor, including loops. See `lem:weight`. -/
theorem split_weight {n : ℕ} (G : Graph n) (x : Fin n) (y : Fin (n+1)) :
    weight (expand G x y) = weight G := by
  change (∏ i, rowFactor (expand G x y) i)⁻¹ = (∏ i, rowFactor G i)⁻¹
  rw [Fin.prod_univ_succAbove _ y,row_new]
  simp only [row_old]
  rw [← mul_prod_erase univ (rowFactor G) (mem_univ x),
    ← mul_prod_erase univ (fun i => if i = x then 1 else rowFactor G i) (mem_univ x)]
  rw [ite_eq_left rfl,one_mul]
  have he : (∏ i ∈ univ.erase x, if i = x then 1 else rowFactor G i) =
      ∏ i ∈ univ.erase x, rowFactor G i :=
    prod_congr rfl (fun _ hi => ite_eq_right (mem_erase.mp hi).1)
  rw [he]

lemma one_line {f : Fin n → ℕ} {a : Fin n} (hp : 0 < f a) (hs : ∑ i, f i = 1)
    (i : Fin n) : f i = if i = a then 1 else 0 := by
  rw [← add_sum_erase univ f (mem_univ a)] at hs
  by_cases h : i = a
  · rw [h,ite_eq_left rfl]
    omega
  rw [ite_eq_right h]
  have h0 : ∑ j ∈ univ.erase a, f j = 0 := by omega
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h0 i
    (mem_erase.mpr ⟨h,mem_univ _⟩)

lemma forced_row {G : Graph n} {a b : Fin n} (h : Forced G a b) (j : Fin n) :
    G a j = if j = b then 1 else 0 :=
  one_line (f := G a) h.2.2.1 h.2.1 j

lemma forced_col {G : Graph n} {a b : Fin n} (h : Forced G a b) (i : Fin n) :
    G i b = if i = a then 1 else 0 :=
  one_line (f := fun k => G k b) h.2.2.1 h.2.2.2.1 i

lemma forced_unique {G : Graph n} {a b c : Fin n} (h : Forced G a b)
    (g : Forced G a c) : b = c := by
  by_contra he
  have hp := g.2.2.1
  rw [forced_row h,ite_eq_right (Ne.symm he)] at hp
  omega

/-- Contraction and expansion recover the matrices in both directions. See `lem:inverse`. -/
theorem inverse {n : ℕ} (G : Graph n) (H : Graph (n+1)) (x : Fin n) (y : Fin (n+1)) :
    contract (expand G x y) x y = G ∧
    (Forced H (y.succAbove x) y → expand (contract H x y) x y = H) := by
  constructor
  · funext i j
    by_cases h : i = x <;> simp [contract,h]
  intro h
  funext i j
  induction i using Fin.succAboveCases y with
  | x =>
    induction j using Fin.succAboveCases y with
    | x => rw [expand_yy,forced_col h,ite_eq_right (forced_ne h).symm]
    | p j => simp [contract]
  | p i =>
    induction j using Fin.succAboveCases y with
    | x => rw [expand_iy,forced_col h]; simp
    | p j =>
      by_cases hi : i = x
      · subst i
        rw [expand_ij,ite_eq_left rfl,forced_row h,ite_eq_right (y.succAbove_ne j)]
      · simp [contract,hi]

end KernelParity
