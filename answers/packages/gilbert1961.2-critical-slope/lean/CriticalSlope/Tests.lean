module

public import CriticalSlope.Power

public section

open Real

namespace CriticalSlope

open MeasureTheory

theorem circuit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H F G : Set Ω} (cover : H ∩ G ⊆ H ∩ F)
    (positive : μ.real H * μ.real G ≤ μ.real (H ∩ G)) :
    μ.real H * (μ.real G - μ.real F) ≤ μ.real (H ∩ F) - μ.real H * μ.real F := by
  rw [mul_sub]
  exact sub_le_sub (positive.trans (measureReal_mono cover)) le_rfl

variable {R X A : Type*} [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    [MeasurableSpace A] {J : Type*} [Fintype J] [Nonempty J] {T : ℕ}
    (ν : R × X → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    {F : Set (R × X → A)} {D w : R → ℝ}

/-- The cell space is a product of a mark class and a location. The
explorations may decide different tests at different placements. -/
theorem test_bound {L b : ℝ} (H : J → Set (R × X → A))
    (Q : ∀ j, Plan (H j) T) (hF : MeasurableSet F)
    (gain : ∀ j, b ≤ (Measure.pi ν).real (H j ∩ F) -
      (Measure.pi ν).real (H j) * (Measure.pi ν).real F)
    (pos : ∀ r, 0 ≤ D r)
    (drop : ∀ i : R × X, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) ≤ D i.1)
    (cost : ∀ r, ∑ j, ∑ x : X, (Measure.pi ν).real ((Q j).queried (r,x)) ≤
      Fintype.card J * L * w r) :
    b ≤ L * ∑ r, w r * D r := by
  let μ := Measure.pi ν
  let q := fun j i => μ.real ((Q j).queried i)
  have day (j : J) : b ≤ ∑ r, (∑ x : X, q j (r,x)) * D r := by
    apply (gain j).trans
    apply (covariance_bound (Q j) ν hF).trans
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (drop (r,x))
      measureReal_nonneg
  have all := Finset.sum_le_sum (s := Finset.univ) fun j _ => day j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at all
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card J : ℝ) from Nat.cast_pos.mpr Fintype.card_pos)
  apply all.trans
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cost r) (pos r)

/-- A local circuit test covers the effect of a forced disc. Its cost
compares mark classes at a common price b. -/
@[expose] def Covered (ν : R × X → Measure A) (F : Set (R × X → A)) (J : Type*) [Fintype J]
    (T : ℕ) (w : R → ℝ) (d c : ℝ) : Prop :=
  ∃ (b : ℝ) (G : Set (R × X → A)) (H : J → Set (R × X → A)) (Q : ∀ j, Plan (H j) T),
    0 < b ∧ (∀ j, H j ∩ G ⊆ H j ∩ F) ∧
    (∀ j, (Measure.pi ν).real (H j) * (Measure.pi ν).real G ≤
      (Measure.pi ν).real (H j ∩ G)) ∧
    (∀ j, b * d ≤ (Measure.pi ν).real (H j) * ((Measure.pi ν).real G -
      (Measure.pi ν).real F)) ∧
    (∀ r, ∑ j, ∑ x : X, (Measure.pi ν).real ((Q j).queried (r,x)) ≤
      Fintype.card J * (b*c) * w r)

theorem covered_bound {d c : ℝ} (hF : MeasurableSet F)
    (pos : ∀ r, 0 ≤ D r)
    (drop : ∀ i : R × X, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) ≤ D i.1)
    (test : Covered ν F J T w d c) :
    d ≤ c * ∑ r, w r * D r := by
  obtain ⟨b,G,H,Q,hb,cover,positive,gain,cost⟩ := test
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_assoc]
  exact test_bound ν H Q hF (fun j => (gain j).trans
    (circuit (Measure.pi ν) (cover j) (positive j))) pos drop cost

/-- A small second moment of the radius tail absorbs the contributions
of expensive marks. -/
theorem absorb {c : R → ℝ} {B : ℝ} (hF : MeasurableSet F)
    (pos : ∀ r, 0 ≤ D r)
    (drop : ∀ i : R × X, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) ≤ D i.1)
    (hw : ∀ r, 0 ≤ w r) (hb : 0 ≤ B) (hc : ∀ r, 0 ≤ c r) (tail : ∑ r, c r ≤ 1/2)
    (tests : ∀ r, w r ≤ B ∨ Covered ν F J T w (w r * D r) (c r)) :
    ∑ r, w r * D r ≤ 2*B * ∑ r, D r := by
  let S := ∑ r, w r * D r
  have hs : 0 ≤ S := Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (pos r)
  have cmp (r : R) : w r * D r ≤ B * D r + c r * S := by
    rcases tests r with e|test
    · exact (mul_le_mul_of_nonneg_right e (pos r)).trans
        (le_add_of_nonneg_right (mul_nonneg (hc r) hs))
    exact (covered_bound ν hF pos drop test).trans
      (le_add_of_nonneg_left (mul_nonneg hb (pos r)))
  have z := Finset.sum_le_sum (s := Finset.univ) fun r _ => cmp r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at z
  have q := mul_le_mul_of_nonneg_right tail hs
  unfold S at *
  linarith

end CriticalSlope
