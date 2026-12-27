module

public import BalanceThresholds.Exchange
import Mathlib.Tactic.Linarith

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E X : Type} [DecidableEq E]

variable [Fintype E] [Nonempty X]

variable {keep : X → Finset E} {k : ℕ} {C : Finset (Finset E)}
  {S J : Finset E} {width : Finset E → ℝ}

theorem deficit_le (keep : X → Finset E) (S : Finset E) (x : X) :
    deficit keep S ≤ #(S \ keep x) :=
  min'_le _ _ (mem_image_of_mem _ (in_profiles keep x))

theorem deficit_attained (keep : X → Finset E) (S : Finset E) :
    ∃ x, #(S \ keep x) = deficit keep S := by
  obtain ⟨A, hA, eq⟩ := mem_image.mp (min'_mem ((profiles keep).image (fun A => #(S \ A)))
    ((profiles_nonempty keep).image _))
  obtain ⟨x, rfl⟩ := of_profile hA
  exact ⟨x, eq⟩

theorem optimum_le (keep : X → Finset E) (C : Finset (Finset E)) (width : Finset E → ℝ)
    (x : X) : optimum keep C width ≤ loss keep C width x := by
  classical
  exact min'_le _ _ (mem_image_of_mem _ (in_profiles keep x))

theorem optimum_attained (keep : X → Finset E) (C : Finset (Finset E))
    (width : Finset E → ℝ) : ∃ x, loss keep C width x = optimum keep C width := by
  classical
  obtain ⟨A, hA, eq⟩ := mem_image.mp (min'_mem ((profiles keep).image (loss id C width))
    ((profiles_nonempty keep).image _))
  obtain ⟨x, rfl⟩ := of_profile hA
  exact ⟨x, eq⟩

omit [Nonempty X] in
/-- Reversing the order of summation recovers the edge cost. See `lem:layers`. -/
theorem loss_eq (keep : X → Finset E) (C : Finset (Finset E))
    (width : Finset E → ℝ) (x : X) :
    loss keep C width x = ∑ e ∈ univ \ keep x, strength C width e := by
  unfold loss strength
  rw [sum_comm (s := univ \ keep x)]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  have same : ((univ \ keep x).filter (· ∈ S)) = S \ keep x := by ext; simp; tauto
  rw [same, sum_const, nsmul_eq_mul, mul_comm]

/-- A common state whose accepted constraints are maximal at every threshold.
    See `lem:nested`. -/
theorem simultaneous (keep : X → Finset E) (chain : Nested C) :
    ∃ x, ∀ S ∈ C, MaxOn keep S (S ∩ keep x) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases ne : C.Nonempty
    · obtain ⟨S, hs, big⟩ := C.exists_max_image card ne
      have sub : ∀ T ∈ C, T ⊆ S := by
        intro T ht
        rcases chain T ht S hs with h | h
        · exact h
        · exact (eq_of_subset_of_card_le h (big T ht)).ge
      have next : Nested (C.erase S) :=
        fun A hA B hB => chain _ (mem_of_mem_erase hA) _ (mem_of_mem_erase hB)
      obtain ⟨x, good⟩ := ih _ (erase_ssubset hs) next
      obtain ⟨y, hy, my⟩ := extend (inter_subset_left (s₁ := S) (s₂ := keep x))
        (show Fits keep (S ∩ keep x) from ⟨x, inter_subset_right⟩)
      refine ⟨y, fun T ht => ?_⟩
      by_cases eq : T = S
      · exact eq.symm ▸ my
      have mx := good T (mem_erase.mpr ⟨eq, ht⟩)
      have h' := sub T ht
      have xy : T ∩ keep x ⊆ keep y := by grind
      have yx := mx.2.2 _ xy
      rw [show T ∩ keep y = T ∩ keep x by ext; grind]
      exact mx
    · obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨x, fun _ hs => (ne ⟨_, hs⟩).elim⟩

end BalanceThresholds
