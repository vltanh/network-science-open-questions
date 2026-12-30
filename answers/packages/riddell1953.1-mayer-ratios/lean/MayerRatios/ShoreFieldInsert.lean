module

public import MayerRatios.ShoreFieldMark
public import MayerRatios.ShoreScenePairs

@[expose] public section

namespace MayerRatios.Shore.Fields

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n : ℕ} {f v h : Space d → ℝ}

/-- Permuting labels identifies the contributions of any two marked labels. -/
lemma same_mark (hf : Repulsive f) (v h : Space d → ℝ) (i j : Fin n) :
    (∫ Y, marked f v h i Y) = ∫ Y, marked f v h j Y := by
  let e := Equiv.swap i j
  have hj : e i = j := Equiv.swap_apply_left _ _
  refine Canon.relabel e _ _ fun X Y hY => ?_
  rw [marked,marked,Canon.boltzmann_equiv e X Y hY hf]
  congr 1
  refine (Fintype.prod_equiv e _ _ (fun k => ?_)).symm
  simp only [hY,← hj,e.injective.eq_iff]

lemma marked_cons (hf : Repulsive f) (v h : Space d → ℝ) (x : Space d)
    (Y : Fin n → Space d) :
    marked f v h (0 : Fin (n+1)) (Fin.cons x Y) = h x * weighted f (blocked f v x) Y := by
  rw [marked,Process.boltzmann_cons hf,Fin.prod_univ_succ,weighted]
  simp only [Fin.cons_zero,Fin.cons_succ,ite_true,Fin.succ_ne_zero,ite_false,
    blocked,avail,prod_mul_distrib]
  ring

/-- Fubini separates the location of the distinguished particle from the blocked field. -/
lemma first_integral (hf : Repulsive f) (hv : Field v) (hh : Field h) (n : ℕ) :
    (∫ Y, marked f v h (0 : Fin (n+1)) Y) =
      ∫ x, h x * ∫ Y : Fin n → Space d, weighted f (blocked f v x) Y := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space d) 0).symm
  have hi := he.integrable_comp_of_integrable (marked_int hf hv hh 0)
  rw [← he.integral_comp']
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_zero']
  exact marked_cons hf v h x Y

def inserted (f v h : Space d → ℝ) (n : ℕ) := ∫ x, h x * coeff f (blocked f v x) n

lemma inserted_eq (hf : Repulsive f) (hv : Field v) (hh : Field h) (n : ℕ) :
    inserted f v h n =
      (∑ i : Fin (n+1), ∫ Y, marked f v h i Y) / (n+1).factorial := by
  have he : (∑ i : Fin (n+1), ∫ Y, marked f v h i Y) =
      (n+1 : ℕ) * (∫ Y, marked f v h (0 : Fin (n+1)) Y) := by
    refine (sum_congr rfl fun i _ => same_mark hf v h i (0 : Fin (n+1))).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [he,first_integral hf hv hh,Nat.factorial_succ,Nat.cast_mul]
  simp only [inserted,coeff,← mul_div_assoc,integral_div]
  field_simp

lemma coeff_derivative (hf : Repulsive f) (hv : Field v) (hh : Field h)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    HasDerivAt (fun s => coeff f (line v h s) (n+1)) (inserted f (line v h t) h n) t := by
  rw [inserted_eq hf (line_field hv hh ht) hh]
  exact (integral_derivative hf hv hh ht (n+1)).div_const _

end
end MayerRatios.Shore.Fields
