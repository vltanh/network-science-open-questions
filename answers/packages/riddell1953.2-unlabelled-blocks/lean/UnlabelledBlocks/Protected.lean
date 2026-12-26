module

public import UnlabelledBlocks.Tilt

/-! Bounding the fixed labelled count by completion on the fixed vertices. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n m r : ℕ} {g : Equiv.Perm (Fin n)} {e : Finset (Fin n)}

private theorem completions (T : Graph n) :
    #{X ∈ protectedGraphs g m r | X ∩ external g = T} ≤
      (#(internal g)).choose (m - #T) := by
  let V := {X ∈ protectedGraphs g m r | X ∩ external g = T}
  have sub (X : Graph n) (hx : X ∈ V) : T ⊆ X := by
    rw [← (mem_filter.mp hx).2]
    exact inter_subset_left
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun X => X \ T) ?_ ?_
  · intro X hx
    obtain ⟨hp, ht⟩ := mem_filter.mp hx
    obtain ⟨hs, hm⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
    refine mem_powersetCard.mpr ⟨?_, by rw [card_sdiff_of_subset (sub X hx), hm]⟩
    intro e he
    obtain ⟨heX, hne⟩ := mem_sdiff.mp he
    by_contra h
    exact hne (ht ▸ mem_inter.mpr ⟨heX, mem_sdiff.mpr ⟨hs heX, h⟩⟩)
  · intro X hx Y hy he
    change X \ T = Y \ T at he
    rw [← sdiff_union_of_subset (sub X hx), he, sdiff_union_of_subset (sub Y hy)]

private theorem tilted_fiber (T : Graph n) {z θ : ℝ} (hm : m < #(internal g))
    (hθ : 1 ≤ θ) (hz : z = (m : ℝ) / (#(internal g) - (m : ℝ))) (hz0 : 0 ≤ z) :
    (#{X ∈ protectedGraphs g m r | X ∩ external g = T} : ℝ) * θ ^ (#(moved g) * r) ≤
      (#(internal g)).choose m * (z * θ ^ 2) ^ #T := by
  let V := {X ∈ protectedGraphs g m r | X ∩ external g = T}
  change (#V : ℝ) * _ ≤ _
  by_cases h : V.Nonempty
  · obtain ⟨X, hx⟩ := h
    obtain ⟨hp, ht⟩ := mem_filter.mp hx
    have hs : #T ≤ m := by
      rw [← ht, ← (mem_powersetCard.mp (mem_filter.mp hp).1).2]
      exact card_le_card inter_subset_left
    have hb : #(moved g) * r ≤ 2 * #T := by rw [← ht]; exact protected_incidence hp
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    refine mul_le_mul ?_ (pow_le_pow_right₀ hθ hb) (by positivity) (by positivity)
    have hV : (#V : ℝ) ≤ (#(internal g)).choose (m - #T) := by
      exact_mod_cast completions (g := g) (m := m) (r := r) T
    rw [hz]
    exact hV.trans (choose_shift hs hm)
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- A finite bound for a term in Burnside's sum. With θ at least one,
put z = m/(N-m), u = z θ², where N counts the pairs on fixed vertices. -/
theorem protected_bound (g : Equiv.Perm (Fin n)) (r : ℕ) {m : ℕ} {θ z u : ℝ}
    (hm : m < #(internal g)) (hθ : 1 ≤ θ)
    (hz : z = (m : ℝ) / (#(internal g) - (m : ℝ)))
    (hu : u = z * θ ^ 2) (hu' : u ≤ 1) :
    (#(protectedGraphs g m r) : ℝ) * θ ^ (#(moved g) * r) ≤
      (#(internal g)).choose m * Real.exp
        ((#(moved g) : ℝ) / 2 * u + #(moved g) * n * u ^ 2) := by
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hm.le))
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  let W := {T ∈ (external g).powerset | g • T = T}
  have hf (X : Graph n) (hx : X ∈ protectedGraphs g m r) : X ∩ external g ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
    rw [smul_finset_inter, external_stable, (mem_filter.mp hx).2.1]
  calc
    _ = ∑ T ∈ W, (#{X ∈ protectedGraphs g m r | X ∩ external g = T} : ℝ) *
        θ ^ (#(moved g) * r) := by
      have hh := sum_fiberwise_of_maps_to (g := fun X => X ∩ external g) hf
        (fun _ => θ ^ (#(moved g) * r))
      simpa only [sum_const, nsmul_eq_mul] using hh.symm
    _ ≤ ∑ T ∈ W, ((#(internal g)).choose m : ℝ) * u ^ #T := by
      rw [hu]
      exact sum_le_sum fun T _ => tilted_fiber T hm hθ hz hz0
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (external_mass g hu0 hu') (by positivity)

end

end UnlabelledBlocks
