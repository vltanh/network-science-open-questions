module

public import StrictExchange.Canonical

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

theorem extremes {s h : ℤ} (low : 0 ≤ s) (high : s ≤ h) (large : 3 ≤ h)
    (gate : 0 ≤ s * (s - h) + 1) : s = 0 ∨ s = h := by
  by_cases e : s = 0
  · exact .inl e
  right
  by_contra d
  have p := mul_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ h-s-1 by omega)
  linarith

/-- In aligned names, the only balanced partitions with cost at most
    the initial one are the initial partition and the clique routes.
    See `thm:classify`. -/
theorem classify (bal : Balanced y (16 * size V)) (aligned : Aligned y)
    (good : cost R.graph y ≤ cost R.graph home) :
    y = home ∨ ∃ S, Witness R.H h S ∧ y = R.route S := by
  obtain ⟨fixed, zero⟩ := R.rigid bal aligned good
  have all := R.uniform bal fixed zero
  have ub := R.tally_le y R.second_ne
  rw [all] at ub
  have gain := R.exact_gain fixed zero
  have nn := R.holes_nn (R.selected y)
  have b : R.bonus y ≤ 1 := bit_le _
  have large : 3 ≤ (h : ℤ) := by exact_mod_cast R.large
  rcases extremes (Int.natCast_nonneg _) ub large (by linarith) with back|full
  · exact .inl (R.home_of_none fixed zero (fun i => (all i).trans back))
  right
  have eq : #(R.selected y) = h := by exact_mod_cast full
  refine ⟨_, ?_, R.forced_route fixed zero (fun i => (all i).trans full)⟩
  by_contra invalid
  have gap := R.hole_gap eq invalid
  rw [full, sub_self, mul_zero] at gain
  omega

theorem decode (bal : Balanced y (16 * size V)) (good : cost R.graph y ≤ cost R.graph home) :
    Same home y ∨ ∃ S, Witness R.H h S ∧ Same (R.route S) y := by
  obtain ⟨σ, al⟩ := align bal
  have move := R.classify (bal.relabel σ) al ((cost_perm _ _ σ).trans_le good)
  have back (z : Plan V k) (eq : σ ∘ y = z) : Same z y := by
    subst z
    exact ⟨σ.symm, by ext; simp⟩
  rcases move with eq|⟨S,wit,eq⟩
  · exact .inl (back _ eq)
  · exact .inr ⟨S,wit,back _ eq⟩

theorem no_tie (bal : Balanced y (16 * size V)) (tie : cost R.graph y = cost R.graph home) :
    Same home y := by
  rcases R.decode bal tie.le with e|⟨S,wit,σ,rfl⟩
  · exact e
  · rw [cost_perm] at tie
    have gain := (R.realizes wit).2.1
    omega

theorem improves (bal : Balanced y (16 * size V)) (lower : cost R.graph y < cost R.graph home) :
    ∃ S, Witness R.H h S ∧ Same (R.route S) y := by
  rcases R.decode bal lower.le with ⟨σ,rfl⟩|e
  · rw [cost_perm] at lower
    exact (lt_irrefl _ lower).elim
  · exact e

end Design

end StrictExchange
end
