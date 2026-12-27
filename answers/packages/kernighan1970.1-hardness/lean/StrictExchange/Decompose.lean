module

public import StrictExchange.Hall

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X B : Type} [Fintype X] [Fintype B] {n q : ℕ} {M : X → B → ℤ}

theorem tally_value (i : B) : ∑ j, bit (i = j) = 1 := by
  simp only [bit_swap i]
  exact bit_one _

theorem residual_table (a : Margins M n (q+1)) {z : X → B} (sz : Balanced z n)
    (live : ∀ u, 0 < M u (z u)) :
    Margins (fun u i => M u i - bit (z u = i)) n q := by
  constructor
  · intro u i
    have e := a.nn u i
    by_cases t : z u = i
    · subst i
      rw [bit_yes rfl]
      exact sub_nonneg.mpr (live u)
    · simpa [t] using e
  · intro u
    rw [sum_sub_distrib, a.row, tally_value]
    omega
  · intro i
    rw [sum_sub_distrib, a.col]
    change _ - load z i = _
    rw [sz i, Nat.cast_add, Nat.cast_one]
    ring

/-- Decompose integer frequencies into balanced assignments with
    their exact multiplicities. See `lem:round-all`. -/
theorem decompose (a : Margins M n q) :
    ∃ z : Fin q → X → B, (∀ t, Balanced (z t) n) ∧
      ∀ u i, ∑ t, bit (z t u = i) = M u i := by
  induction q generalizing M with
  | zero =>
    refine ⟨Fin.elim0, fun t => Fin.elim0 t, fun u i => ?_⟩
    have upper := single_le_sum (f := M u) (fun j _ => a.nn u j) (mem_univ i)
    have lower := a.nn u i
    rw [a.row] at upper
    simp only [Finset.univ_eq_empty, sum_empty]
    omega
  | succ q ih =>
    obtain ⟨x, s, ht⟩ := one_round a (by omega)
    obtain ⟨z, bal, eq⟩ := ih (residual_table a s ht)
    refine ⟨Fin.cases x z, ?_, fun u i => ?_⟩
    · intro t
      cases t using Fin.cases with
      | zero => exact s
      | succ t => exact bal t
    · rw [Fin.sum_univ_succ]
      simp [eq]

end StrictExchange
end
