module

public import TailCut.Defs

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace TailCut


private lemma column {V K : Type} [Fintype V] [Fintype K]
    (x : V → ℝ) (P : V → K) :
    (∑ h : K, (∑ v : V, if P v = h then x v else 0)^2) =
      ∑ v : V, ∑ w : V, if P v = P w then x v*x w else 0 := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq]
  by_cases h : P v = P w
  · simp [h]
  simp [h,Ne.symm h]

/-- The class projection masses give the within-class trace. See `lem:trace`. -/
theorem traceIdentity {V K I : Type} [Fintype V] [Fintype K] [Fintype I]
    (U : V → I → ℝ) (P : V → K) (l : I → ℝ) :
    energy l (mass U P) = traceCost (spectral U l) P := by
  unfold energy mass traceCost spectral
  simp_rw [column, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h : P v = P w <;> simp [h,mul_assoc]

/-- Complementing a truncated score fills the missing eigenvalues. See `lem:shift`. -/
theorem scoreIdentity {V K I : Type} [Fintype V] [Fintype K] [Fintype I]
    (U : V → I → ℝ) (P : V → K) (l : I → ℝ) (s : Finset I) (H : ℝ)
    (ho : ∀ v w, spectral U (fun _ => 1) v w = if v = w then 1 else 0) :
    energy (filled s l H) (mass U P) + score s l (mass U P) H =
      H * Fintype.card V := by
  have total : (∑ i, mass U P i) = Fintype.card V := by
    have t := traceIdentity U P (fun _ => 1)
    unfold traceCost energy at t
    simp only [ho,one_mul] at t
    convert t using 1
    rw [show (Fintype.card V:ℝ) = ∑ _ : V, (1:ℝ) by simp]
    apply sum_congr rfl
    intro v _
    rw [sum_eq_single v]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · simp
  unfold energy score
  rw [← total, Finset.mul_sum]
  have ht : univ.filter (fun i : I => i ∈ s) = s := by ext; simp
  conv_lhs => rhs; rw [← ht]
  rw [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold filled
  split <;> ring

end TailCut
