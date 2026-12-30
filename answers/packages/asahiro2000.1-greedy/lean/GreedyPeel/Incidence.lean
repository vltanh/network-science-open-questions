module

public import GreedyPeel.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GreedyPeel



/-- Inserting a minimum degree vertex bounds the incidence sum over any old subset. See `lem:insert`. -/
theorem insertion {V : Type} [DecidableEq V] (E : V → V → ℝ) (S W : Finset V) (v : V)
    (hn : ∀ x y, 0 ≤ E x y) (hs : ∀ x y, E x y = E y x)
    (hz : E v v = 0) (hw : W ⊆ S) (hv : v ∉ S)
    (hm : ∀ x ∈ S, degree E S v ≤ degree E (insert v S) x) :
    let d := degree E S v
    let p := degree E W v
    let C := volume E S W
    ((W.card : ℝ)-1)*d ≤ C ∧
    volume E (insert v S) W = C + p ∧
    volume E (insert v S) (insert v W) ≤ C + 2*d ∧
    volume E (insert v S) (insert v S) = volume E S S + 2*d := by
  have hd : degree E (insert v S) v = degree E S v := by
    simp only [degree,sum_insert hv,hz,zero_add]
  have hp : degree E W v ≤ degree E S v :=
    sum_le_sum_of_subset_of_nonneg hw (fun y _ _ => hn v y)
  have hh : ∀ U : Finset V,
      volume E (insert v S) U = volume E S U + degree E U v := by
    intro U
    unfold volume degree
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [sum_insert hv,hs x v,add_comm]
  have hw' : v ∉ W := fun h => hv (hw h)
  refine ⟨?_,hh W,?_,?_⟩
  · have h : (∑ _x ∈ W, degree E S v) ≤ volume E (insert v S) W :=
      sum_le_sum fun x hx => hm x (hw hx)
    rw [sum_const,nsmul_eq_mul,hh] at h
    linarith
  · rw [show volume E (insert v S) (insert v W) =
        degree E (insert v S) v + volume E (insert v S) W by
          exact sum_insert hw',hh W,hd]
    linarith
  · rw [show volume E (insert v S) (insert v S) =
        degree E (insert v S) v + volume E (insert v S) S by
          exact sum_insert hv,hh S,hd]
    ring

end GreedyPeel
