module

public import BalanceThresholds.Obstruction

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E : Type} (N : Network V E ℤˣ) [Fintype E] [DecidableEq E]
  {C : Finset E} {e f : E}

omit [DecidableEq E] [Fintype E] in
theorem triple (x y z : V → ℤˣ) (d : E) :
    x (N.src d) * y (N.src d) * z (N.src d) * N.gain d =
      (x (N.src d) * N.gain d) * (y (N.src d) * N.gain d) * (z (N.src d) * N.gain d) := by
  rw [show x (N.src d) * N.gain d * (y (N.src d) * N.gain d) =
      x (N.src d) * y (N.src d) * (N.gain d * N.gain d) by ac_rfl,
      show N.gain d * N.gain d = 1 by rcases Int.units_eq_one_or (N.gain d) with h | h <;> simp [h],
      mul_one, mul_assoc (x (N.src d) * y (N.src d))]

omit [DecidableEq E] in
theorem violation {d : E} {x : V → ℤˣ} (bad : d ∉ N.satisfied x) :
    x (N.src d) * N.gain d = -x (N.dst d) :=
  Int.units_ne_iff_eq_neg.mp (mt (N.satisfies _ _).mpr bad)

/-- Within a minimal obstruction we can correct a pair of violations without
    changing any other constraint in it. See `lem:pair`. -/
theorem correct_pair (hc : Obstruction N.satisfied C) (x : V → ℤˣ)
    (he : e ∈ C \ N.satisfied x) (hf : f ∈ C \ N.satisfied x) (ne : e ≠ f) :
    ∃ w, C \ N.satisfied w = ((C \ N.satisfied x).erase e).erase f := by
  obtain ⟨ec, ex⟩ := mem_sdiff.mp he
  obtain ⟨fc, fx⟩ := mem_sdiff.mp hf
  obtain ⟨y, hy⟩ := hc.2 _ (erase_ssubset ec)
  obtain ⟨z, hz⟩ := hc.2 _ (erase_ssubset fc)
  have ey : e ∉ N.satisfied y := fun h => hc.1 ⟨y, by grind⟩
  have fz : f ∉ N.satisfied z := fun h => hc.1 ⟨z, by grind⟩
  let w := fun a => x a * y a * z a
  have we : e ∈ N.satisfied w := by
    rw [N.satisfies]
    unfold w
    rw [N.triple, N.violation ex, N.violation ey, neg_mul_neg,
      (N.satisfies z e).mp (hz (by grind))]
  have wf : f ∈ N.satisfied w := by
    rw [N.satisfies]
    unfold w
    rw [N.triple, N.violation fx, (N.satisfies y f).mp (hy (by grind)),
      N.violation fz, neg_mul, neg_mul_neg]
  refine ⟨w, ?_⟩
  ext d
  by_cases good : d ∈ C ∧ d ≠ e ∧ d ≠ f
  · have eq : d ∈ N.satisfied w ↔ d ∈ N.satisfied x := by
      rw [N.satisfies, N.satisfies]
      unfold w
      rw [N.triple, (N.satisfies y d).mp (hy (by grind)),
        (N.satisfies z d).mp (hz (by grind))]
      simp
    grind
  · grind

/-- Every state violates an odd number of constraints in a minimal signed
    obstruction. See `lem:parity`. -/
theorem odd_loss (hc : Obstruction N.satisfied C) (x : V → ℤˣ) :
    #(C \ N.satisfied x) % 2 = 1 := by
  induction hn : #(C \ N.satisfied x) using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have pos := card_pos.mpr (sdiff_nonempty.mpr
      (show ¬ C ⊆ N.satisfied x from fun h => hc.1 ⟨x, h⟩))
    by_cases small : n ≤ 1
    · omega
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp
      (show 1 < #(C \ N.satisfied x) by omega)
    obtain ⟨w, hw⟩ := N.correct_pair hc x ha hb ne
    have hw' : #(C \ N.satisfied w) = n - 2 := by
      rw [hw, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, hb⟩), card_erase_of_mem ha]
      omega
    have step := ih _ (show n - 2 < n by omega) w hw'
    omega

end BalanceThresholds.Network
