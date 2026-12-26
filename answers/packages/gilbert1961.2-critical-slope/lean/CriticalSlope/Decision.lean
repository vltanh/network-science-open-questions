module

public import CriticalSlope.Changes

public section

open MeasureTheory

namespace CriticalSlope

variable {I A : Type*} [DecidableEq I] [MeasurableSpace A]
variable {E : Set (I → A)} {T : ℕ} (P : Plan E T)
variable [Fintype I] (ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)]

/-- A plan deciding E bounds its covariance with another measurable event F.
Only resampling effects for F enter the cost. -/
theorem covariance_bound {F : Set (I → A)} (hF : MeasurableSet F) :
    (Measure.pi ν).real (E ∩ F) - (Measure.pi ν).real E * (Measure.pi ν).real F ≤
      ∑ i, (Measure.pi ν).real (P.queried i) *
        ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) := by
  let μ := Measure.pi ν
  let L := fun t => (three μ).real (loss P F t)
  have step {t : ℕ} (ht : t < T) : L (t+1) - L t ≤
      ∑ i, (μ.real (seenAt P (t+1) i) - μ.real (seenAt P t i)) *
        (μ.prod μ).real (Drops F i) := by
    have sub : loss P F (t+1) ⊆ loss P F t ∪ dropAt P F t := by
      intro p h
      by_cases w : hybrid P t p ∈ F
      · exact Or.inr ⟨w,h.2⟩
      exact Or.inl ⟨h.1,w⟩
    have z := (measureReal_mono (μ := three μ) sub).trans (measureReal_union_le _ _)
    have d := change_cost P ν hF ht
    simp_rw [fresh_prob P ν ht] at d
    exact (sub_le_iff_le_add'.mpr z).trans d
  have start : L 0 = μ.real E - μ.real (E ∩ F) := by
    have e : loss P F 0 = (E \ (E ∩ F)) ×ˢ (Set.univ : Set ((I → A) × (I → A))) := by
      ext p
      have zero : mix (∅ : Finset I) p.1 p.2.1 = p.1 := by ext i; simp [mix]
      simp [loss, hybrid, P.empty, zero]
    have diff := measureReal_sdiff (μ := μ) (show E ∩ F ⊆ E from Set.inter_subset_left)
      (P.event.inter hF)
    unfold L
    rw [e,three,measureReal_prod_prod,diff]
    simp
  have sum := Finset.sum_le_sum (s := Finset.range T)
    fun t ht => step (Finset.mem_range.mp ht)
  rw [Finset.sum_range_sub, start, Finset.sum_comm] at sum
  have eq : L T = _ := last_loss P ν hF
  rw [eq] at sum
  apply le_trans _ (sum.trans ?_)
  · unfold μ
    exact le_of_eq (by ring)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul, Finset.sum_range_sub (fun t => μ.real (seenAt P t i))]
  have e : seenAt P 0 i = ∅ := by ext x; simp [seenAt, P.empty]
  rw [e, measureReal_empty, sub_zero]
  exact le_rfl

/-- Decision bound on arbitrary products of cell laws. The influence counts
a change from occurrence to nonoccurrence under a fresh sample of the cell. -/
theorem query_bound :
    (Measure.pi ν).real E * (1 - (Measure.pi ν).real E) ≤
      ∑ i, (Measure.pi ν).real (P.queried i) *
        ((Measure.pi ν).prod (Measure.pi ν)).real (Drops E i) := by
  have z := covariance_bound P ν P.event
  rw [Set.inter_self] at z
  exact (le_of_eq (by ring)).trans z

/-- Averaging over the possible placements of a cut allows a different
exploration order for each placement. -/
theorem average_bound {J : Type*} [Fintype J] [Nonempty J]
    (Q : J → Plan E T) {ρ : ℝ}
    (budget : ∀ i, ∑ j, (Measure.pi ν).real ((Q j).queried i) ≤ Fintype.card J * ρ) :
    (Measure.pi ν).real E * (1 - (Measure.pi ν).real E) ≤
      ρ * ∑ i, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops E i) := by
  have s := Finset.sum_le_sum (s := Finset.univ) fun j _ => query_bound (Q j) ν
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at s
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card J : ℝ) from Nat.cast_pos.mpr Fintype.card_pos)
  apply s.trans
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (budget i) measureReal_nonneg

end CriticalSlope
