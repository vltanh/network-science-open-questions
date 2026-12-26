module

public import UnlabelledBlocks.Ratios

/-! A finite external-orbit estimate in terms of moved vertices and a tilted variable. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n m r : ℕ} {g : Equiv.Perm (Fin n)} {e : Finset (Fin n)}

private theorem positive_cycle {C : Graph n} (hC : C ∈ outerCycles g) : 0 < #C := by
  obtain ⟨e, _, rfl⟩ := mem_image.mp hC
  exact card_pos.mpr ⟨e, self_mem_copies _ _⟩

theorem orbit_power_bound (g : Equiv.Perm (Fin n)) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∑ O ∈ outerCycles g, u ^ #O ≤
      (#(moved g) : ℝ) / 2 * u + #(moved g) * n * u ^ 2 := by
  rw [← sum_filter_add_sum_filter_not _ (fun O => #O = 1)]
  apply add_le_add
  · refine (sum_le_card_nsmul _ _ u ?_).trans ?_
    · intro O hO
      rw [(mem_filter.mp hO).2, pow_one]
    · rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hu
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact_mod_cast single_orbit_bound g
  · refine (sum_le_card_nsmul _ _ (u ^ 2) ?_).trans ?_
    · intro O hO
      obtain ⟨ho, hne⟩ := mem_filter.mp hO
      have := positive_cycle ho
      exact pow_le_pow_of_le_one hu hu' (by omega)
    · rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_filter_le (outerCycles g) (fun O => ¬#O = 1)).trans
        (card_outerCycles g)

/-- Summing over invariant sets of external edges is bounded by an exponential
with a linear term for transpositions and a quadratic term for all other orbits. -/
theorem external_mass (g : Equiv.Perm (Fin n)) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∑ X ∈ (external g).powerset with g • X = X, u ^ #X ≤
      Real.exp ((#(moved g) : ℝ) / 2 * u + #(moved g) * n * u ^ 2) := by
  let W := {X ∈ (external g).powerset | g • X = X}
  let f := fun X : Graph n => X.image (copies (Subgroup.zpowers g))
  have hf (X : Graph n) (hx : X ∈ W) : f X ⊆ outerCycles g :=
    image_mono (f := copies (Subgroup.zpowers g)) (mem_powerset.mp (mem_filter.mp hx).1)
  have hid (X : Graph n) (hx : X ∈ W) : (f X).biUnion id = X :=
    recover_fixed (mem_filter.mp hx).2
  have hinj : Set.InjOn f ↑W := by
    intro X hx Y hy he
    rw [← hid X hx, ← hid Y hy, he]
  calc
    _ = ∑ S ∈ W.image f, ∏ O ∈ S, u ^ #O := by
      rw [sum_image hinj]
      refine sum_congr rfl fun X hx => ?_
      have hcard := cycle_partition (E := external g) (g := g) (hf X hx)
      rw [hid X hx] at hcard
      rw [prod_pow_eq_pow_sum, hcard]
    _ ≤ ∑ S ∈ (outerCycles g).powerset, ∏ O ∈ S, u ^ #O := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact image_subset_iff.mpr fun X hx => mem_powerset.mpr (hf X hx)
      · exact fun S _ _ => prod_nonneg fun _ _ => pow_nonneg hu _
    _ = ∏ O ∈ outerCycles g, (1 + u ^ #O) := (prod_one_add _).symm
    _ ≤ _ := (Real.prod_one_add_le_exp_sum _ (fun _ => pow_nonneg hu _)).trans
      (Real.exp_le_exp.mpr (orbit_power_bound g hu hu'))

/-- Every protected vertex contributes r incidences and an external
edge contributes at most two. -/
theorem protected_incidence {X : Graph n} (hx : X ∈ protectedGraphs g m r) :
    #(moved g) * r ≤ 2 * #(X ∩ external g) := by
  have hp := mem_powersetCard.mp (mem_filter.mp hx).1
  have hdeg (i : Fin n) (hi : i ∈ moved g) :
      r ≤ #{e ∈ X ∩ external g | i ∈ e} := by
    apply ((mem_filter.mp hx).2.2 i hi).trans (card_le_card ?_)
    intro e he
    obtain ⟨heX, hie⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨heX, mem_sdiff.mpr ⟨hp.1 heX, ?_⟩⟩, hie⟩
    exact fun hint => (mem_sdiff.mp ((mem_powersetCard.mp hint).1 hie)).2 hi
  apply (le_sum_card_inter hdeg).trans
  rw [mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ 2 ?_
  intro e he
  exact (card_le_card (inter_subset_right (s₁ := moved g) (s₂ := e))).trans
    (mem_powersetCard.mp (hp.1 (mem_inter.mp he).1)).2.le

end

end UnlabelledBlocks
