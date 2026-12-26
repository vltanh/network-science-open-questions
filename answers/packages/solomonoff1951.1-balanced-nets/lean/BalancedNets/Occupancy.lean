module

public import BalancedNets.Weights
import Mathlib.Tactic.Ring

/-! Exact set occupancy for any fixed collection of rows. -/

public section

namespace BalancedNets

open Finset

variable {V : Type*}

private lemma prod_bit (U : Finset V) (P : V → Prop) :
    ∏ x ∈ U, bit (P x) = bit (∀ x ∈ U, P x) := by
  by_cases h : ∀ x ∈ U, P x
  · rw [bit_of_true h]
    exact prod_eq_one fun x hx => bit_of_true (h x hx)
  · rw [bit_of_false h]
    obtain ⟨x, hx⟩ := not_forall.mp h
    exact prod_eq_zero (not_imp.mp hx).1 (bit_of_false (not_imp.mp hx).2)

variable [DecidableEq V]

/-- Inclusion and exclusion over destinations in `J` that fail to occur. -/
private lemma inversion (L J : Finset V) :
    bit (L = J) = ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * bit (L ⊆ J \ K) := by
  have h1 (x : V) : bit (x ∈ L) = 1 - bit (x ∉ L) := by
    by_cases h : x ∈ L <;> simp [h]
  have h2 (K : Finset V) : (∀ x ∈ K, x ∉ L) ↔ Disjoint L K :=
    ⟨fun h => disjoint_right.mpr fun {_} hx => h _ hx, fun h _ hx => disjoint_right.mp h hx⟩
  have he : L = J ↔ L ⊆ J ∧ ∀ x ∈ J, x ∈ L :=
    ⟨by rintro rfl; exact ⟨Subset.rfl, fun _ h => h⟩,
      fun h => Subset.antisymm h.1 fun _ hx => h.2 _ hx⟩
  rw [he, bit_and, ← prod_bit]
  simp_rw [h1]
  rw [prod_sub (fun _ => (1 : ℝ)) (fun x => bit (x ∉ L)), mul_sum]
  apply sum_congr rfl
  intro K _
  rw [prod_const_one, mul_one, prod_bit, h2, subset_sdiff, bit_and]
  ring

variable [Fintype V]

private lemma containment (g : Net V) (F R W : Finset V) :
    F.biUnion g \ R ⊆ W ↔ ∀ x, g x ⊆ if x ∈ F then R ∪ W else univ := by
  constructor
  · intro h x
    by_cases hx : x ∈ F
    · rw [ite_eq_left hx]
      intro y hy
      by_cases hr : y ∈ R
      · exact mem_union.mpr (.inl hr)
      · exact mem_union.mpr (.inr (h (mem_sdiff.mpr
          ⟨mem_biUnion.mpr ⟨x, hx, hy⟩, hr⟩)))
    · rw [ite_eq_right hx]
      exact subset_univ _
  · intro h y hy
    obtain ⟨hy, hr⟩ := mem_sdiff.mp hy
    obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
    have h' := h x hy
    rw [ite_eq_left hx] at h'
    exact (mem_union.mp h').resolve_left hr

variable (p : Draw V) (d : V → ℕ)

lemma rows_contained (F R W : Finset V) :
    (∑ g, mass p d g * bit (F.biUnion g \ R ⊆ W)) =
      cap p (R ∪ W) ^ (∑ x ∈ F, d x) := by
  simp_rw [containment]
  rw [mass_boxes p d (fun x => if x ∈ F then R ∪ W else univ)]
  have h (x : V) : cap p (if x ∈ F then R ∪ W else univ) ^ d x =
      if x ∈ F then cap p (R ∪ W) ^ d x else 1 := by
    by_cases hx : x ∈ F <;> simp [hx]
  simp only [h, prod_ite_mem, univ_inter, prod_pow_eq_pow_sum]

theorem occupancy (F R J : Finset V) :
    (∑ g, mass p d g * bit (F.biUnion g \ R = J)) =
      ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
        cap p (R ∪ (J \ K)) ^ (∑ x ∈ F, d x) := by
  simp_rw [inversion, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro K _
  rw [← rows_contained, mul_sum]
  apply sum_congr rfl
  intro g _
  ring

end BalancedNets
