module

public import StrictExchange.Averages

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {P B : Type} [Fintype P]

theorem margin_numbers {d l q : ℤ} (hd : 0 ≤ d) (side : l = 10 * (d+1)) (area : q = 2*l^2) :
    8*l*d ≤ q ∧ 4*(4*l+2*d) ≤ q ∧ 4*(4*l+2*d)*d < q := by
  subst q l
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem strict_margin {d l q a z w c I : ℤ} (hd : 0 ≤ d) (side : l = 10*(d+1))
    (area : q = 2*l^2) (ha : 0 ≤ a) (hz : 0 ≤ z) (split : 1 ≤ a + z)
    (loss : 2*a + z ≤ I) (holes : w ≤ z+d)
    (bound : c ≤ (2*l^2 + 2*l*d)*a + (4*l + 2*d)*w) : 2*c + q + 1 ≤ 2*q*I := by
  obtain ⟨al, zl, dl⟩ := margin_numbers hd side area
  have hq : 0 ≤ q := by rw [area]; positivity
  have cap := mul_le_mul_of_nonneg_left holes (show 0 ≤ 4*l+2*d by omega)
  have sum : 4*c < q*(5*a+z+1) := by
    rw [← area] at bound
    linarith only [mul_le_mul_of_nonneg_right al ha, mul_le_mul_of_nonneg_right zl hz,
      dl, bound, cap]
  have finish := mul_le_mul_of_nonneg_left (show 5*a+z+3 ≤ 4*I by omega) hq
  have : 4*c+2*q < 4*(q*I) := by linarith only [sum, finish]
  rw [mul_assoc 2 q I]
  omega

theorem site_eq (P : Type) [Fintype P] : (factor P : ℤ) = 2 * width P ^ 2 := by
  rw [factor_eq]
  unfold width
  rw [side_card]
  push_cast
  ring

theorem constant_line {A : Grid P B} (quiet : lines A = 0) (i j k : Slot P) :
    A i j = A i k := by
  by_contra ne
  exact bit_zero quiet i ⟨j,k,ne⟩

def horizontal (y : Site P → B) : Grid P B := fun i j => y (i,j,false)

def vertical (y : Site P → B) : Grid P B := fun j i => y (i,j,true)

def nonuniform (y : Site P → B) : Prop := ∃ s t, y s ≠ y t

theorem shape_zero (y : Site P → B) (h : lines (horizontal y) = 0)
    (v : lines (vertical y) = 0) (z : rung (horizontal y) (vertical y) = 0) :
    ¬ nonuniform y := by
  let a := spare P
  have across (i : Slot P) : horizontal y i a = vertical y a i := no_gap z (free_col _)
  have down (j : Slot P) : horizontal y a j = vertical y j a := no_gap z (free_row _)
  have all (s : Site P) : y s = horizontal y a a := by
    rcases s with ⟨i,j,_|_⟩
    · exact (constant_line h i j a).trans ((across i).trans
        ((constant_line v a i a).trans (across a).symm))
    · exact (constant_line v j i a).trans ((down j).symm.trans (constant_line h a j a))
  rintro ⟨s,t,ne⟩
  exact ne ((all s).trans (all t).symm)

/-- In a divided group, internal cost exceeds the mean number of
    changed terminal labels by more than half an edge. See `lem:margin`. -/
theorem site_margin (y : Site P → B) (e : nonuniform y) :
    2 * (charge (horizontal y) (vertical y) + charge (vertical y) (horizontal y)) +
      factor P + 1 ≤ 2 * (factor P : ℤ) * inner (horizontal y) (vertical y) := by
  let A := horizontal y
  let D := vertical y
  have a := lines_nn A
  have b := lines_nn D
  have z := rung_nn A D
  have side : width P = 10 * (ports P + 1) := by
    unfold width ports
    rw [side_card]
    push_cast
    rfl
  refine strict_margin (Int.natCast_nonneg _) side (site_eq P) (add_nonneg a b) z ?_
    ?_ (defects_le A D) (total_charge A D)
  · by_contra! bad
    exact shape_zero y (show lines A = 0 by omega) (show lines D = 0 by omega)
      (show rung A D = 0 by omega) e
  · unfold inner
    change 2 * (lines A + lines D) + rung A D ≤ along A + along D + rung A D
    linarith only [varying_cost A, varying_cost D]

end StrictExchange
end
