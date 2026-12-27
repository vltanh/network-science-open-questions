module

public import StrictExchange.Margin

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {P B X : Type} [Fintype P] [Fintype X] {n : ℕ}
  {y : Fiber X P → B} {r : Fin (factor P) → X → B}

def piece (y : Fiber X P → B) (u : X) : Site P → B := fun i => y (u,i)

def inside (y : Fiber X P → B) : ℤ :=
  ∑ u, inner (horizontal (piece y u)) (vertical (piece y u))

def tip (p : P) (d : Bool) : Site P := (port p, port p, d)

def exposure (g : Site P → B) (p : P) (b : Bool) : ℤ :=
  ∑ s, bit (g (tip p b) ≠ g s)

def bothEnds (g : Site P → B) : ℤ :=
  ∑ p, (exposure g p false + exposure g p true)

theorem exposure_rows (g : Site P → B) :
    ∑ p, exposure g p false = charge (horizontal g) (vertical g) := by
  unfold charge exposure
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

theorem exposure_cols (g : Site P → B) :
    ∑ p, exposure g p true = charge (vertical g) (horizontal g) := by
  unfold charge exposure
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  rfl

theorem ends_bound (g : Site P → B) :
    2 * bothEnds g + ((factor P : ℤ) + 1) * bit (nonuniform g) ≤
      2 * (factor P : ℤ) * inner (horizontal g) (vertical g) := by
  by_cases hv : nonuniform g
  · rw [bit_yes hv, mul_one, bothEnds, sum_add_distrib, exposure_rows, exposure_cols,
      ← add_assoc]
    exact site_margin g hv
  · have stable (a b : Site P) : g a = g b := by
      by_contra diff
      exact hv ⟨a,b,diff⟩
    have ex (p : P) (b : Bool) : exposure g p b = 0 := by
      unfold exposure
      exact sum_eq_zero fun s _ => bit_no (not_not.mpr (stable _ _))
    rw [bit_no hv, mul_zero, add_zero, bothEnds]
    simp only [ex, add_zero, sum_const_zero, mul_zero]
    have nn (A : Grid P B) : 0 ≤ along A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nn _
    unfold inner
    exact mul_nonneg (by positivity) (add_nonneg (add_nonneg (nn _) (nn _)) (rung_nn ..))

theorem total_ends (ok : Rounds y r n) (mixed : Mixed y) :
    (∑ u, bothEnds (piece y u)) + factor P < (factor P : ℤ) * inside y := by
  have all := sum_le_sum fun u (_ : u ∈ univ) => ends_bound (piece y u)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, mul_assoc] at all
  have two := split_count ok mixed
  change 2 ≤ ∑ u, bit (nonuniform (piece y u)) at two
  have lower := mul_le_mul_of_nonneg_left two (show 0 ≤ (factor P : ℤ)+1 by omega)
  unfold inside
  linarith only [all,lower]

end StrictExchange
end
