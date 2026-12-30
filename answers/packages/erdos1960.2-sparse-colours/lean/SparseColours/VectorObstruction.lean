module

public import SparseColours.Vector
public import SparseColours.VectorPlant

/-! An early failure test separates the joint law from all larger binomial delays. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours

namespace VectorLaw
open Occ

variable {a c η : ℝ} {Q R n b D t : ℕ}

theorem early_eq (p Q R n t : ℕ) [NeZero p] (hQ : p ≤ Q) :
    avg (fun ω => earlyProper hQ t (hitTimes p Q R n ω)) = failureProb (Fin n) p 0 t := by
  have he (ω : Full n) :
      earlyProper hQ t (hitTimes p Q R n ω) =
        if total (feasible p 0) 0 ω.val ≤ (t:ℝ) then (1:ℝ) else 0 := by
    simp only [earlyProper,← Nat.cast_le (α:=ℝ),cast_hitTimes,Nat.add_zero]
  simp only [he]
  rw [failureProb,Fintype.card_fin]
  congr 1
  exact Subsingleton.elim _ _

private theorem coin_step (σ : Fin b → Bool) :
    avg (fun u : Bool =>
      Real.exp (-(heads (Fin.cons (α:=fun _ : Fin (b+1) => Bool) u σ) : ℝ))) ≤
      Real.exp (-1/4) * Real.exp (-(heads σ : ℝ)) := by
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Real.add_one_le_exp 1])
  have hp : 0 < Real.exp (-(heads σ : ℝ)) := Real.exp_pos _
  simp only [avg,Fintype.card_bool,Nat.cast_ofNat,Fintype.sum_bool,cons_heads,
    Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_one,neg_add,Real.exp_add,
    Nat.cast_zero,neg_zero,Real.exp_zero]
  have h : (Real.exp (-1)+1)/2 ≤ Real.exp (-1/4) := by
    linarith only [he,Real.add_one_le_exp (-1/4)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h hp.le)

private theorem coin_laplace (b : ℕ) :
    fairMean b (fun j => Real.exp (-(j:ℝ))) ≤ Real.exp (-(b:ℝ)/4) := by
  induction b with
  | zero => simp [fairMean,heads]
  | succ b ih =>
    rw [fairMean,avg_prepend,avg_comm]
    refine (avg_le (fun σ => coin_step σ)).trans ?_
    rw [mul_avg]
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

theorem binomial_early (z t b : ℕ) :
    fairMean b (fun j => if z+j ≤ t then 1 else 0) ≤ Real.exp (t-(b:ℝ)/4) := by
  have h (σ : Fin b → Bool) : (if z+heads σ ≤ t then (1 : ℝ) else 0) ≤
      Real.exp t * Real.exp (-(heads σ:ℝ)) := by
    rw [← Real.exp_add]
    split
    · apply Real.one_le_exp_iff.mpr
      exact sub_nonneg.mpr (by exact_mod_cast (show heads σ ≤ t by omega))
    · exact (Real.exp_pos _).le
  refine (avg_le h).trans ?_
  rw [mul_avg,sub_eq_add_neg,Real.exp_add,← neg_div]
  exact mul_le_mul_of_nonneg_left (coin_laplace b) (Real.exp_pos _).le

private theorem eventually_small (A : ℕ) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(c*n)) ≤ (η/2)/(n:ℝ)^A := by
  let C := (A+1).factorial/c^(A+1)
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(η/2))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn'
  have ht : C/(η/2) ≤ n := hN.le.trans (by exact_mod_cast hn)
  have hp : 0 < (n:ℝ) := by positivity
  refine (exp_power (A+1) hc hn').trans ?_
  rw [pow_succ (n:ℝ) A,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := (div_le_iff₀ (by positivity)).mp ht
  change C * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hp.le A)]

private theorem early_shift_bound {p : ℕ} (ha : 0 < a) (hD : 8/a ≤ D)
    (hb : a*n ≤ b) (hQ : p ≤ Q) (z : HitIndex p Q R n → ℕ) :
    fairMean b (fun j => earlyProper hQ (n/D) (fun i => z i+j)) ≤
      Real.exp (-(a/8*n)) := by
  refine (binomial_early (z (⟨0,by omega⟩,⟨0,by omega⟩)) (n/D) b).trans ?_
  have h : 8 ≤ (D:ℝ)*a := (div_le_iff₀ ha).mp hD
  have hf : (D:ℝ)*(n/D:ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n D
  apply Real.exp_le_exp.mpr
  linarith only [hb,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (n/D)),
    mul_le_mul_of_nonneg_right hf ha.le]

end VectorLaw

open VectorLaw Occ

/-- Theorem `thm:shift-obstruction`. The early proper colouring test separates
the law from arbitrary nonnegative translations with a linear number of fair trials. -/
theorem shift_obstruction : ShiftObstruction := by
  intro p Q R _ hp hQ a ha
  obtain ⟨D,hd⟩ := exists_nat_gt (max 128 (max (8 * ((p:ℝ)+1) * penalty 1) (8/a)))
  have hD : 128 ≤ D := by exact_mod_cast (le_max_left _ _).trans hd.le
  have hP : 8 * ((p:ℝ)+1) * penalty 1 ≤ D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hd.le)
  have h₈ : 8/a ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hd.le)
  obtain ⟨η,hη,hclique⟩ := early_lower hp D hD hP
  refine ⟨D,η/2,by omega,by positivity,?_⟩
  filter_upwards [hclique,eventually_small (paletteExcess p)
    (by positivity : 0 < a/8) hη] with n hn hs
  intro b hb z
  rw [early_eq]
  have hh := (early_shift_bound ha h₈ hb hQ z).trans hs
  apply le_sub_iff_add_le.mpr
  refine (add_le_add le_rfl hh).trans ?_
  rw [← add_div,add_halves]
  exact hn

end SparseColours
