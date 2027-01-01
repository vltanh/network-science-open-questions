module

public import CliqueSubdivisions.PivotStepMoment

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {n D b : ℕ} {L : ℝ}

lemma Moment.prefix_charge (P : EdgeSet n → Prop) (hP : Monotone P)
    (m : Fin (n.choose 2)) (F : EdgeSet n → Prop) :
    ((m.val:ℝ)+1) * prob uniformOrder (fun π => atStep P π m ∧ F (through π m)) =
      ∑ S, prefixLaw m S * (if F S then ((pivots P S).card:ℝ) else 0) := by
  let c := (Fintype.card (Ordering n):ℝ)⁻¹
  let w (S : EdgeSet n) := if F S then c else 0
  rw [prefix_expectation]
  refine Eq.trans ?_ ((reverse_sum P hP m w).trans ?_)
  · congr 1
    unfold prob
    apply sum_congr rfl
    intro π _
    by_cases hp : atStep P π m
    · simp only [hp,true_and,↓reduceIte]
      rfl
    simp [hp]
  apply sum_congr rfl
  intro π _
  unfold w
  split <;> simp [uniformOrder,c,Ordering,mul_comm]

lemma Moment.restricted_mean {X : Type} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (F : X → Prop) (g : X → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (he : (∑ x, w x * (if F x then g x ^ 2 else 0)) ≤ C^2) :
    (∑ x, w x * (if F x then g x else 0)) ≤ C * Real.sqrt (prob w F) := by
  let u (x : X) := if F x then Real.sqrt (w x) * g x else 0
  let v (x : X) := if F x then Real.sqrt (w x) else 0
  have hu (x : X) : u x ^ 2 = w x * (if F x then g x ^ 2 else 0) := by
    by_cases hx : F x <;> simp [u,hx,mul_pow,Real.sq_sqrt (hw x)]
  have hv (x : X) : v x ^ 2 = if F x then w x else 0 := by
    by_cases hx : F x <;> simp [v,hx,Real.sq_sqrt (hw x)]
  have huv (x : X) : u x * v x = w x * (if F x then g x else 0) := by
    by_cases hx : F x
    · simp only [u,v,hx,↓reduceIte]
      rw [mul_right_comm,Real.mul_self_sqrt (hw x)]
    simp [u,v,hx]
  have hp : 0 ≤ prob w F := prob_nonneg hw F
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp]
  have h := sum_mul_sq_le_sq_mul_sq univ u v
  simp_rw [huv,hu,hv] at h
  exact h.trans (mul_le_mul_of_nonneg_right he hp)

/-- An event restricted to profiles with controlled branch loads incurs at most
a square root loss when observed at the first successful step. -/
theorem step_sqrt (m : Fin (n.choose 2)) (F : EdgeSet n → Prop) (hD : 4 ≤ D) (hL : 0 ≤ L)
    (hF : ∀ S, F S → 32 ≤ coreSize S ∧ 160*Bare.coreCost S ≤ coreSize S ∧
      ¬ hubs (D+1) 1 S ∧ 2 ≤ coreSurplus S ∧
      2*(coreSize S:ℝ)+coreSurplus S ≤ L*coreSurplus S) :
    ((m.val:ℝ)+1) * prob uniformOrder (fun π => atStep (hubs D b) π m ∧ F (through π m)) ≤
      16 * ((b*D*(D+1):ℕ)*L) * Real.sqrt (prob (prefixLaw m) F) := by
  have hw : ∀ S, 0 ≤ prefixLaw m S := fun _ => prob_nonneg uniform_nonneg _
  rw [Moment.prefix_charge _ (hubs_mono _ _)]
  exact Moment.restricted_mean hw F (fun S => ((pivots (hubs D b) S).card:ℝ)) (by positivity)
    (Moment.graph_pivots b F hD hL hF (prefixLaw m) hw (prefix_total m) (prefix_const m))

end

end CliqueSubdivisions.Pivot
