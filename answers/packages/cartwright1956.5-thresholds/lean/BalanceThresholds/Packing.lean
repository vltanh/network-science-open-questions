module

public import BalanceThresholds.Bridge

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E X I : Type} [DecidableEq E] [Fintype E] [Nonempty X]
  {keep : X → Finset E} {S : Finset E}

/-- A fractional packing of inconsistent subsystems lower bounds every
    repair at one level. See `lem:packing`. -/
theorem packing (active : Finset I) (block : I → Finset E) (p : I → ℝ)
    (inside : ∀ i ∈ active, block i ⊆ S)
    (bad : ∀ i ∈ active, ¬ Fits keep (block i))
    (pos : ∀ i ∈ active, 0 ≤ p i)
    (cap : ∀ e ∈ S, (∑ i ∈ active, if e ∈ block i then p i else 0) ≤ 1) :
    (∑ i ∈ active, p i) ≤ deficit keep S := by
  obtain ⟨x, hx⟩ := deficit_attained keep S
  calc
    _ ≤ ∑ i ∈ active, ∑ e ∈ S \ keep x, if e ∈ block i then p i else 0 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨e, he, fail⟩ := not_subset.mp
        (show ¬ block i ⊆ keep x from fun sub => bad i hi ⟨x, sub⟩)
      have mem : e ∈ S \ keep x := mem_sdiff.mpr ⟨inside i hi he, fail⟩
      have nn : ∀ d ∈ S \ keep x, 0 ≤ if d ∈ block i then p i else 0 := by
        intro d _
        split
        · exact pos i hi
        · exact le_refl _
      simpa only [he, ite_true] using single_le_sum nn mem
    _ = _ := sum_comm
    _ ≤ ∑ _e ∈ S \ keep x, (1 : ℝ) := sum_le_sum fun e he => cap e (mem_sdiff.mp he).1
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, hx]

/-- Layer-dependent packings certify a lower bound on the threshold area.
    See `prop:certificate`. -/
theorem packed_area (C : Finset (Finset E)) (width : Finset E → ℝ)
    (active : Finset E → Finset I) (block : I → Finset E) (p : Finset E → I → ℝ)
    (hw : ∀ S ∈ C, 0 ≤ width S)
    (inside : ∀ S ∈ C, ∀ i ∈ active S, block i ⊆ S)
    (bad : ∀ S ∈ C, ∀ i ∈ active S, ¬ Fits keep (block i))
    (pos : ∀ S ∈ C, ∀ i ∈ active S, 0 ≤ p S i)
    (cap : ∀ S ∈ C, ∀ e ∈ S, (∑ i ∈ active S, if e ∈ block i then p S i else 0) ≤ 1) :
    (∑ S ∈ C, width S * ∑ i ∈ active S, p S i) ≤ area keep C width :=
  sum_le_sum fun S hs => mul_le_mul_of_nonneg_left
    (packing _ _ _ (inside S hs) (bad S hs) (pos S hs) (cap S hs)) (hw S hs)

end BalanceThresholds
