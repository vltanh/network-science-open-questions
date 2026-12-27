module

public import StrictExchange.Cross

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X P B : Type} {π : Equiv.Perm (X × P)}

variable [Fintype P]

variable [Fintype X]

theorem incident (π : Equiv.Perm (X × P)) (y : Fiber X P → B) (u : Fiber X P) :
    ∑ v, bit ((liftGraph π).Adj u v) * bit (y u ≠ y v) =
      bit (y u ≠ y (twin π u)) +
      (bit (y u ≠ y (roll X P u)) + bit (y u ≠ y ((roll X P).symm u))) := by
  rw [← sum_congr (s₁ := univ) rfl (fun v _ => (bit_mul ((liftGraph π).Adj u v)
    (bit (y u ≠ y v))).symm)]
  rw [← sum_filter, neighbors, sum_insert, sum_insert, sum_singleton]
  · simp [rolls_ne]
  · simp [twin_ne_inverse, twin_ne_roll]

theorem backward_sum (y : Fiber X P → B) :
    ∑ u, bit (y u ≠ y ((roll X P).symm u)) =
      ∑ u, bit (y u ≠ y (roll X P u)) := by
  rw [← Equiv.sum_comp (roll X P) (fun u => bit (y u ≠ y ((roll X P).symm u)))]
  refine sum_congr rfl fun v _ => ?_
  rw [Equiv.symm_apply_apply, bit_sym]

theorem layers_sum (f : Fiber X P → ℤ) :
    ∑ u, f u = (∑ a, f (tile a false)) + ∑ a, f (tile a true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, tile, sum_add_distrib]
  rw [add_comm]

def rungsCost (π : Equiv.Perm (X × P)) (y : Fiber X P → B) : ℤ :=
  ∑ a, bit (y (tile a false) ≠ y (tile (wiring π a) true))

theorem twin_sum (π : Equiv.Perm (X × P)) (y : Fiber X P → B) :
    ∑ v, bit (y v ≠ y (twin π v)) = 2 * rungsCost π y := by
  rw [layers_sum, two_mul, rungsCost]
  simp only [twin_h, twin_v]
  congr 1
  rw [← Equiv.sum_comp (wiring π) (fun a =>
    bit (y (tile a true) ≠ y (tile ((wiring π).symm a) false)))]
  refine sum_congr rfl fun a _ => ?_
  rw [Equiv.symm_apply_apply, bit_sym]

theorem forward_sum (y : Fiber X P → B) :
    ∑ v, bit (y v ≠ y (roll X P v)) =
      ∑ u, (along (horizontal (piece y u)) + along (vertical (piece y u))) := by
  rw [layers_sum, sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type, sum_comm]
    rfl

end StrictExchange
end
