module

public import CliqueSubdivisions.SimplicityAssignment
public import CliqueSubdivisions.Weights

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {s u : ℕ}

def total (x : ListX s u) := ∑ i, (x i).val

def product (x : ListX s u) := ∏ i, coeff (x i).val

def term (v : ℕ) (x : ListX s u) := if total x = v then product x else 0

lemma product_pos (x : ListX s u) : 0 < product x :=
  prod_pos fun _ _ => by unfold coeff; positivity

lemma term_nonneg (v : ℕ) (x : ListX s u) : 0 ≤ term v x := by
  unfold term
  split
  · exact (product_pos _).le
  exact le_rfl

lemma sum_term (s u v : ℕ) : (∑ x : ListX s u, term v x) = weight s u v := rfl

lemma cost_nonneg (x : ListX s u) : 0 ≤ cost x :=
  sum_nonneg fun _ _ => by positivity

private def down (u : ℕ) (i : Fin s) : ListX s u ≃ ListX s u :=
  Equiv.piCongrRight fun j => if j = i then Equiv.subRight 1 else Equiv.refl _

private lemma down_other (x : ListX s u) {i j : Fin s} (h : j ≠ i) : down u i x j = x j := by
  simp [down,Equiv.piCongrRight_apply,Pi.map,h]

private lemma down_val (x : ListX s u) {i : Fin s} (h : x i ≠ 0) :
    (x i).val = (down u i x i).val + 1 := by
  have he : down u i x i = x i - 1 := by
    simp [down,Equiv.piCongrRight_apply,Pi.map]
  rw [he, Fin.val_sub_one_of_ne_zero h]
  have : (x i).val ≠ 0 := fun hn => h (Fin.ext hn)
  omega

private lemma down_total (x : ListX s u) {i : Fin s} (h : x i ≠ 0) :
    total x = total (down u i x) + 1 := by
  unfold total
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ
    (fun j => (down u i x j).val) (mem_univ i), add_assoc, down_val x h]
  congr 1
  exact sum_congr rfl fun _ hj => congrArg Fin.val (down_other x (mem_erase.mp hj).1).symm

private lemma coeff_step (j : ℕ) : coeff (j+1) * ((j:ℝ)+1+2) = coeff j := by
  unfold coeff
  rw [show j + 1 + 2 = (j+2)+1 by omega, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma down_product (x : ListX s u) {i : Fin s} (h : x i ≠ 0) :
    product x * ((x i).val + 2 : ℝ) = product (down u i x) := by
  unfold product
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => coeff (down u i x j).val) (mem_univ i), mul_assoc, down_val x h, Nat.cast_add,
    Nat.cast_one, coeff_step]
  exact congrArg (· * _) (prod_congr rfl fun j hj => by rw [down_other x (mem_erase.mp hj).1])

private lemma step_bound (x : ListX s u) (i : Fin s) :
    term u x * ((x i).val * ((x i).val + 3 : ℝ)) ≤
      term (u-1) (down u i x) * (2 * ((down u i x i).val + 1 : ℝ)) := by
  by_cases ht : total x = u
  · by_cases h : x i = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero]
      exact mul_nonneg (term_nonneg _ _) (by positivity)
    have he : total (down u i x) = u-1 := by
      have := down_total x h
      omega
    rw [term,term,ite_eq_left ht, ite_eq_left he, ← down_product x h,
      ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← down_val x h]
    have hp := (product_pos x).le
    have hn := Nat.cast_nonneg (α := ℝ) (x i).val
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hn, sq_nonneg ((x i).val:ℝ)]) hp
  rw [term,ite_eq_right ht,zero_mul]
  exact mul_nonneg (term_nonneg _ _) (by positivity)

private lemma transfer_cost (s u : ℕ) :
    (∑ x : ListX s u, term u x * cost x) ≤
      weight s u (u-1) * (2 * (((u-1:ℕ):ℝ) + s)) := by
  let f (i : Fin s) (x : ListX s u) := term (u-1) x * (2 * ((x i).val + 1 : ℝ))
  calc
    _ ≤ ∑ x : ListX s u, ∑ i, f i (down u i x) := by
      apply sum_le_sum
      intro x _
      rw [cost, mul_sum]
      exact sum_le_sum fun i _ => step_bound x i
    _ = ∑ x : ListX s u, ∑ i, f i x := by
      rw [sum_comm, sum_comm (s := (univ : Finset (ListX s u))) (f := fun x i => f i x)]
      exact sum_congr rfl fun i _ => Equiv.sum_comp (down u i) (f i)
    _ = _ := by
      rw [← sum_term, sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases h : total x = u-1
      · unfold f
        rw [← mul_sum, ← mul_sum, sum_add_distrib, ← Nat.cast_sum, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← h]
        rfl
      simp [f,term,h]

lemma weighted_cost (hu : 2*u ≤ s) :
    (∑ x : ListX s u, term u x * cost x) ≤ weight s u u * (18 * u) := by
  have hw (v : ℕ) : 0 ≤ weight s u v := by
    rw [← sum_term]
    exact sum_nonneg fun _ _ => term_nonneg _ _
  by_cases hz : u = 0
  · subst u
    rw [Nat.cast_zero, mul_zero, mul_zero]
    apply sum_nonpos
    intro x _
    by_cases ht : total x = 0
    · have h : ∀ i, (x i).val = 0 := fun i => Nat.eq_zero_of_le_zero
        ((single_le_sum (f := fun j => (x j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq ht)
      simp [cost,h]
    simp [term,ht]
  refine (transfer_cost s u).trans ?_
  have h₁ : ((u-1:ℕ):ℝ) = (u:ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ u by omega),Nat.cast_one]
  have h₂ : 2*(u:ℝ) ≤ s := by exact_mod_cast hu
  have hr := weight_ratio s u (u-1)
  rw [Nat.sub_add_cancel (show 1 ≤ u by omega),h₁,sub_add_cancel] at hr
  rw [h₁]
  calc
    _ ≤ weight s u (u-1) * (6 * ((s:ℝ) - (u-1))) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₂]) (hw _)
    _ = 6 * (((s:ℝ) - (u-1)) * weight s u (u-1)) := by ring
    _ ≤ 6 * (3 * u * weight s u u) := mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = _ := by ring

end

end CliqueSubdivisions.Simplicity
