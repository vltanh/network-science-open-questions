module

public import Pendant.Walk

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

/-- Incidence counts on consecutive layers and across the cut. See `lem:layers`. -/
theorem layers (m k : ℕ) (hk : k < m) :
    (m.choose (k+1):ℝ)*(k+1) = m*((m-1).choose k:ℝ) ∧
    (m.choose k:ℝ)*(m-k) = m*((m-1).choose k:ℝ) := by
  have e := Nat.add_one_mul_choose_eq (m-1) k
  have d := Nat.choose_mul_succ_eq (m-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at e d
  constructor
  · exact_mod_cast e.symm
  · have hh := congrArg (fun z : ℕ => (z:ℝ)) d
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk.le] at hh
    linarith only [hh]

private lemma counts (m k a b e c : ℝ) (hm : 1 ≤ m) (hb : 0 ≤ b)
    (ha : a*(k+1) = m*e) (he : b*(m-k) = m*e) :
    k*(m-1)*e ≤ a*((k+1)*(m-1)*(0-c)^2) + b*(k*(m-1)*(1-c)^2) := by
  have hd : 0 ≤ (m-1)*b*(m*c-k)^2 :=
    mul_nonneg (mul_nonneg (by linarith) hb) (sq_nonneg _)
  have eq : a*(k+1) = b*(m-k) := ha.trans he.symm
  apply le_of_mul_le_mul_left _ (by linarith : 0 < m)
  linarith only [hd,congrArg (fun z : ℝ => z*m*(m-1)*c^2) eq,
    congrArg (fun z : ℝ => k*(m-1)*z) he]

variable [DecidableEq V]

private lemma constLayer (H : Finset V) (r : ℕ) (u d x c : ℝ) (hu : u ≤ d) :
    ((Fintype.card V).choose r:ℝ) * (u*(x-c)^2) ≤ layerMass H r d (fun _ => x) c := by
  calc
    _ = ∑ _A ∈ layer V r, u*(x-c)^2 := by
      rw [sum_const,nsmul_eq_mul]
      simp [layer]
    _ ≤ _ := by
      apply sum_le_sum
      intro A _
      exact mul_le_mul_of_nonneg_right (hu.trans (le_add_of_nonneg_right (by positivity)))
        (sq_nonneg _)

/-- The free-center cost of the occupancy indicator dominates a multiple of the exit count per neighbor. See `lem:mass`. -/
theorem massBound {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (c : ℝ) :
    (k:ℝ)*(Fintype.card V - 1)*((Fintype.card V - 1).choose k : ℝ) ≤
      sliceMass H k (indicator V) c := by
  obtain ⟨ha,he⟩ := layers _ _ hk
  have hm : (1:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  refine le_trans (counts _ _ _ _ _ c hm (by positivity) ha he) ?_
  exact add_le_add (constLayer H (k+1) _ _ 0 c le_rfl)
    (constLayer H k _ _ 1 c (le_add_of_nonneg_left (by positivity)))

end Pendant
