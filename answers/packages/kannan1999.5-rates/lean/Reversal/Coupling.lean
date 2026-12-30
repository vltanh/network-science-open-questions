module

public import Reversal.Entropy

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Reversal


open scoped BigOperators

private theorem reverseSum {V I : Type} [Fintype I] [Fintype V] (S : Frame V I)
    (g : V → I → ℝ) :
    (∑ x, ∑ i, g (S.go x i) (S.turn x i i)) = ∑ x, ∑ i, g x i := by
  let r : V × I → V × I := fun p => (S.go p.1 p.2, S.turn p.1 p.2 p.2)
  have ri : Function.Involutive r := by
    rintro ⟨x,i⟩
    exact Prod.ext (S.back x i) (S.label x i)
  have e := Equiv.sum_comp ri.toPerm (fun p : V × I => g p.1 p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  exact e

private theorem omitOne {I : Type} [Fintype I] (f : I → ℝ) (i : I) :
    (∑ j, if j = i then 0 else f j) = (∑ j, f j) - f i := by
  have eq (j : I) : (if j = i then 0 else f j) = f j - if j = i then f j else 0 := by
    split <;> simp
  simp_rw [eq]
  rw [sum_sub_distrib]
  simp

private theorem balance {V I : Type} [Fintype I] [Fintype V] (S : Frame V I)
    (g : V → ℝ) : (∑ x, ∑ j, g (S.go x j)) = (Fintype.card I : ℝ) * ∑ x, g x := by
  rw [reverseSum S (fun x _ => g x)]
  simp [mul_sum]

private theorem transport {V I : Type} [Fintype I] [Fintype V] (S : Frame V I)
    (g : V → I → ℝ) :
    (∑ x, ∑ i, ∑ j, if j = i then 0 else g x i + g (S.go x j) (S.turn x j i)) =
      2*((Fintype.card I : ℝ)-1) * ∑ x, ∑ i, g x i := by
  have h (x : V) (j : I) :
      (∑ i, if j = i then 0 else g x i + g (S.go x j) (S.turn x j i)) =
      (∑ i, g x i) + (∑ i, g (S.go x j) i) -
      (g x j + g (S.go x j) (S.turn x j j)) := by
    simp_rw [@eq_comm I j]
    rw [omitOne (fun i => g x i + g (S.go x j) (S.turn x j i)),sum_add_distrib,
      (S.turn x j).sum_comp (g (S.go x j))]
  have h' (x : V) :
      (∑ i, ∑ j, if j = i then 0 else g x i + g (S.go x j) (S.turn x j i)) =
      (Fintype.card I : ℝ)*(∑ i, g x i) + (∑ j, ∑ i, g (S.go x j) i) -
      ((∑ j, g x j) + ∑ j, g (S.go x j) (S.turn x j j)) := by
    rw [sum_comm]
    simp_rw [h]
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib]
    simp
  simp_rw [h']
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    reverseSum S g,balance S (fun y => ∑ i, g y i)]
  ring

/-- The sum over directed edges contracts by the factor from the coupling. See `thm:decay`. -/
theorem decay {V I : Type} [Fintype I] [Nonempty I] [Fintype V] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) :
    (Fintype.card I : ℝ) * cost S (walk S f) ≤
      (Fintype.card I - 1 : ℝ) * cost S f := by
  have h := sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun i _ => localStep S f hf x i))
  rw [transport S (around S f)] at h
  simp_rw [← mul_sum] at h
  unfold cost
  linarith

/-- The directed edge sum bounds one step of entropy dissipation from above. See `lem:dissipation`. -/
theorem dissipation {V I : Type} [Fintype I] [Nonempty I] [Fintype V] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) :
    2*(Fintype.card I : ℝ) * (raw f - raw (walk S f)) ≤ cost S f := by
  let C := (Fintype.card I : ℝ)
  let F := walk S f
  have cp : 0 < C := by unfold C; exact_mod_cast Fintype.card_pos
  have h (x : V) : 2*C*(f x*Real.log (f x)-F x*Real.log (F x)) ≤
      ∑ i, ((f x-f (S.go x i))*(Real.log (f x)+1)) := by
    have hv := walk_pos S hf x
    have w := tangent (F x) 1 (f x) 1 hv one_pos (hf x) one_pos
    simp only [edge,Real.log_one,sub_zero,div_one,mul_one] at w
    rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    have t : 2*C*F x = C*f x + ∑ i, f (S.go x i) := by
      unfold F
      rw [walk_scale,sum_add_distrib]
      simp [C]
    linarith only [mul_le_mul_of_nonneg_left w cp.le,
      congrArg (fun z => z * (Real.log (f x)+1)) t]
  have bound := sum_le_sum (s := univ) (fun x _ => h x)
  rw [← mul_sum,sum_sub_distrib] at bound
  refine le_trans bound (le_of_eq ?_)
  have aug : (∑ x, ∑ i, f (S.go x i) * (Real.log (f x)+1)) =
      ∑ x, ∑ i, f x * (Real.log (f (S.go x i))+1) := by
    have z := reverseSum S (fun y j => f y*(Real.log (f (S.go y j))+1))
    simpa only [S.back] using z
  simp_rw [sub_mul,sum_sub_distrib]
  rw [aug,← sum_sub_distrib]
  unfold cost
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold around edge
  ring

/-- The entropy drop over any number of steps is bounded by the change in the edge form. See `thm:budget`. -/
theorem budget {V I : Type} [Fintype I] [Nonempty I] [Fintype V] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) (t : ℕ) :
    2*(raw f - raw ((walk S)^[t] f)) ≤ cost S f - cost S ((walk S)^[t] f) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let g := ((walk S)^[t] f)
    have pos : ∀ x, 0 < g x := by
      unfold g
      clear ih
      induction t with
      | zero => exact hf
      | succ t ih => rw [Function.iterate_succ_apply']; exact walk_pos S ih
    have high : 2*(raw g - raw (walk S g)) ≤ cost S g - cost S (walk S g) := by
      have cp : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
      apply le_of_mul_le_mul_left _ cp
      linarith only [decay S g pos,dissipation S g pos]
    rw [Function.iterate_succ_apply']
    change 2*(raw f - raw (walk S g)) ≤ cost S f - cost S (walk S g)
    linarith

end Reversal
