module

public import CliqueSubdivisions.BareReadyDefs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

open Histogram

variable {n B : ℕ}

def degreeMoment (x : Fin n → ℕ) := ∑ i, (i.val + 4)^128 * x i

def graphMoment (S : EdgeSet n) := degreeMoment (truncate n (coreCounts S))

/-- Power sum over degrees at least four in a truncated histogram. -/
def powerMoment (p : ℕ) (x : Fin n → ℕ) := ∑ i, (i.val + 4)^p * x i

def coreMoment (p : ℕ) (S : EdgeSet n) := powerMoment p (truncate n (coreCounts S))

private def highPower (p d : ℕ) := if 4 ≤ d then d^p else 0

private lemma core_moment_eq (p : ℕ) (S : EdgeSet n) :
    coreMoment p S = ∑ v ∈ core (host S),
      highPower p (nbr (host S) (core (host S)) v).card := by
  let A := core (host S)
  let d (v : Fin n) := (nbr (host S) A v).card
  calc
    _ = ∑ i : Fin n, ∑ v ∈ A, if d v = i.val+4 then (i.val+4)^p else 0 := by
      unfold coreMoment powerMoment
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have hd : d v ≤ n := by simpa [d] using card_le_univ (nbr (host S) A v)
      change _ = highPower p (d v)
      by_cases h : 4 ≤ d v
      · let j : Fin n := ⟨d v - 4, by omega⟩
        have hj : d v = j.val + 4 := by unfold j; simp only; omega
        rw [sum_eq_single j]
        · rw [ite_eq_left hj, ← hj, highPower, ite_eq_left h]
        · intro i _ hi
          exact ite_eq_right fun h' => hi (Fin.ext (by omega))
        · simp
      · rw [highPower, ite_eq_right h]
        exact sum_eq_zero fun i _ => ite_eq_right (by omega)

private lemma vertex_bounds {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    (d-2)*(d+1) ≤ 4*(d-2) + highPower p d ∧
      d-2 ≤ (if 3 ≤ d then 1 else 0) + highPower p d := by
  by_cases hd : 4 ≤ d
  · have h₁ : (d-2)*(d+1) ≤ d^2 := by
      have ht : d-2+2 = d := by omega
      nlinarith only [congrArg (· * (d+1)) ht, ht, hd]
    have h₂ := Nat.pow_le_pow_right (show 0 < d by omega) hp
    have h₃ := Nat.le_self_pow (show p ≠ 0 by omega) d
    rw [highPower, ite_eq_left hd]
    omega
  · have : d < 4 := by omega
    interval_cases d <;> norm_num [highPower]

lemma moment_cost {p : ℕ} (hp : 2 ≤ p) (S : EdgeSet n) :
    coreCost S ≤ 4 * coreSurplus S + coreMoment p S := by
  rw [coreCost, coreSurplus, core_moment_eq, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => (vertex_bounds hp _).1

lemma moment_surplus {p : ℕ} (hp : 2 ≤ p) (S : EdgeSet n) :
    coreSurplus S ≤ supply (host S) 3 + coreMoment p S := by
  rw [coreSurplus, supply, core_moment_eq, card_filter, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => (vertex_bounds hp _).2

lemma moment_hub (p : ℕ) (S : EdgeSet n) (hB : 4 ≤ B) (h : hubs B 1 S) :
    B^p ≤ coreMoment p S := by
  obtain ⟨v,hv⟩ := card_pos.mp h
  obtain ⟨hc, hd⟩ := mem_filter.mp hv
  rw [core_moment_eq]
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hc)
  rw [highPower, ite_eq_left (hB.trans hd)]
  exact Nat.pow_le_pow_left hd _

lemma cost_bound (S : EdgeSet n) :
    coreCost S ≤ 4 * coreSurplus S + graphMoment S :=
  moment_cost (p:=128) (by decide) S

lemma surplus_bound (S : EdgeSet n) :
    coreSurplus S ≤ supply (host S) 3 + graphMoment S :=
  moment_surplus (p:=128) (by decide) S

lemma hub_moment (S : EdgeSet n) (hB : 4 ≤ B) (h : hubs B 1 S) :
    B^128 ≤ graphMoment S :=
  moment_hub 128 S hB h

end Bare
end CliqueSubdivisions
