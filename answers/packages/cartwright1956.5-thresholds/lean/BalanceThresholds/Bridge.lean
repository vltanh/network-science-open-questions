module

public import BalanceThresholds.Cycle

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E : Type} (N : Network V E ℤˣ) [DecidableEq V] [Fintype V]
  [Fintype E] [DecidableEq E] {C : Finset E}

theorem feasible_even (even : ∀ v, N.degree C v % 2 = 0) (fit : Fits N.satisfied C) :
    (∏ d ∈ C, N.gain d) = 1 := by
  obtain ⟨x, hx⟩ := fit
  have eq := N.discrepancy_sign x C
  rwa [N.even_iff.mp even, one_mul, sdiff_eq_empty_iff_subset.mpr hx,
    card_empty, pow_zero] at eq

/-- Minimal inconsistent edge sets are precisely negative cycles.
    See `lem:obstruction`. -/
theorem negative_of_minimal (bad : Obstruction N.satisfied C) : N.NegativeCycle C := by
  have sign (x : V → ℤˣ) :
      (∏ d ∈ C, x (N.src d) * x (N.dst d)) * (∏ d ∈ C, N.gain d) = -1 := by
    rw [N.discrepancy_sign, sign_power, N.odd_loss bad x, pow_one]
  have minus : (∏ d ∈ C, N.gain d) = -1 := by simpa using sign (fun _ => 1)
  refine ⟨⟨?_, N.even_iff.mpr ?_, ?_⟩, minus⟩
  · by_contra emp
    exact bad.1 ⟨fun _ => 1, by rw [not_nonempty_iff_eq_empty.mp emp]; exact empty_subset _⟩
  · intro x
    apply mul_right_cancel (b := (∏ d ∈ C, N.gain d))
    rw [one_mul, sign, minus]
  · intro A sub ne even
    obtain ⟨d, hd⟩ := ne
    obtain ⟨x, hx⟩ := bad.2 _ (erase_ssubset (sub.1 hd))
    have dx : d ∉ N.satisfied x := fun h => bad.1 ⟨x, by grind⟩
    have one := N.feasible_even even (bad.2 A sub)
    have diff : A \ N.satisfied x = {d} := by have := sub.1; ext; grind
    have eq := N.discrepancy_sign x A
    rw [N.even_iff.mp even, one, one_mul, diff, card_singleton, pow_one] at eq
    exact (by decide : (1 : ℤˣ) ≠ -1) eq

theorem minimal_of_negative (neg : N.NegativeCycle C) : Obstruction N.satisfied C := by
  have fail : ¬ Fits N.satisfied C := by
    intro fit
    exact (by decide : (1 : ℤˣ) ≠ -1) ((N.feasible_even neg.1.2.1 fit).symm.trans neg.2)
  obtain ⟨A, sub, bad⟩ := minimal_conflict fail
  have cycle := (N.negative_of_minimal bad).1
  have eq : A = C := Subset.antisymm sub (by
    by_contra no
    exact neg.1.2.2 _ ⟨sub, no⟩ cycle.1 cycle.2.1)
  exact eq ▸ bad

/-- Thresholding is exact for every weighting precisely when negative
    cycles are pairwise edge-disjoint. See `cor:cycles`. -/
theorem exact_iff_cycles :
    (∀ (L : Finset (Finset E)) (w : Finset E → ℝ), Nested L → (∀ S ∈ L, 0 ≤ w S) →
      optimum N.satisfied L w = area N.satisfied L w) ↔
    ∀ A B, N.NegativeCycle A → N.NegativeCycle B → A ≠ B → Disjoint A B := by
  rw [N.exact_iff]
  exact ⟨fun h A B a b => h A B (N.minimal_of_negative a) (N.minimal_of_negative b),
    fun h A B a b => h A B (N.negative_of_minimal a) (N.negative_of_minimal b)⟩

end BalanceThresholds.Network
