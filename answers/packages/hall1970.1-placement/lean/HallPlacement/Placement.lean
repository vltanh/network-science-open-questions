module

public import HallPlacement.Assignment
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace HallPlacement
open Finset

variable {V K : Type} [Fintype V] [Fintype K]

/-- Twice the unordered placement cost, in terms of the site Gram matrix. -/
def twiceCost (C G : Array2 V) (π : Equiv.Perm V) : ℝ :=
  ∑ a, ∑ x, C a x * (G (π a) (π a) + G (π x) (π x) - 2 * G (π a) (π x))

theorem energy {C L : Array2 V} (G : Array2 V) (π : Equiv.Perm V)
    (off : ∀ a x, a ≠ x → C a x = -L a x)
    (row : ∀ a, ∑ x, L a x = 0) (col : ∀ x, ∑ a, L a x = 0) :
    twiceCost C G π = 2 * pair L (relabel G π) := by
  have h₁ : (∑ a, ∑ x, L a x * G (π a) (π a)) = 0 := by
    simp only [← sum_mul, row, zero_mul, sum_const_zero]
  have h₂ : (∑ a, ∑ x, L a x * G (π x) (π x)) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, col, zero_mul, sum_const_zero]
  calc
    _ = ∑ a, ∑ x, (2 * (L a x * G (π a) (π x)) - L a x * G (π a) (π a)
        - L a x * G (π x) (π x)) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
      by_cases e : a = x
      · subst x; ring
      · rw [off a x e]; ring
    _ = _ := by simp only [sum_sub_distrib, h₁, h₂, sub_zero, pair, relabel, mul_sum]

omit [Fintype V] in
theorem product_expansion {I T : Type} [Fintype I] [Fintype T]
    (P : I → Array2 V) (Q : T → Array2 V) (α : I → ℝ) (β : T → ℝ)
    (a b x y : V) :
    entries (fun k : I × T => α k.1 * β k.2) (fun k => P k.1) (fun k => Q k.2)
      a b x y = (∑ i, α i * P i a x) * ∑ j, β j * Q j b y := by
  rw [entries, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem placement_bound {P Q : K → Array2 V} {w t : K → ℝ} {L G J : Array2 V}
    {c : ℝ} (π : Equiv.Perm V)
    (hp : ∀ k, Projection (P k)) (hq : ∀ k, Projection (Q k))
    (ht : ∀ k, t k ≤ w k)
    (hj : ∀ a x, J (π a) (π x) = J a x)
    (he : ∀ a b x y, entries w P Q a b x y = (c * J a x - L a x) * G b y)
    {u v : V → V → V → ℝ} {r s : V → ℝ}
    (cert : Dual (entries t P Q) u v r s) :
    c * pair J G - ceilingSum w P Q + ceilingSum t P Q -
      ((∑ a, r a) + ∑ b, s b) ≤ pair L (relabel G π) := by
  have hJ : pair J (relabel G π) = pair J G := by
    unfold pair relabel
    refine Fintype.sum_equiv π _ _ fun a => Fintype.sum_equiv π _ _ fun x => ?_
    rw [hj]
  have eq : score w P Q π = c * pair J G - pair L (relabel G π) := by
    rw [cells, ← hJ]
    simp only [he, sub_mul, sum_sub_distrib, pair, relabel, mul_assoc, mul_sum]
  have h := certificate hp hq ht cert π
  rw [eq] at h
  linarith

end HallPlacement
