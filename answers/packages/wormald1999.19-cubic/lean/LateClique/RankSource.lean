module

public import LateClique.RankCredit
public import LateClique.ScheduleMass

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}

open Filter Topology

def rankBound (E U : EdgeSet k) (j : ℕ) :=
  rankReserve E U j + ∑ q ∈ U, credit E (U.erase q) j

lemma rankBound_step (hd : 3 ≤ d) (he : Target d E) (hp : p ∈ E) (hj : 1 < j) :
    rankBound E (E.erase p) j ≤ rankBound E (E.erase p) (j-1) := by
  let U := E.erase p
  have hu : U ⊆ E := erase_subset _ _
  have hj' : 1 < (j:ℝ) := by exact_mod_cast hj
  have h1 : 0 < (j:ℝ)-1 := by linarith
  have h2 : 0 < (j:ℝ) := by linarith
  have h0 : (j:ℝ) * (j-1:ℝ) ≤ pairCount E U j := by
    have hl := pair_lower E U j
    unfold outsidePairs at hl
    push_cast at hl
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) #(support U)) h2.le]
  unfold rankBound
  apply le_trans (add_le_add_left (rankReserve_step hd he hu hj.le) _)
  rw [add_assoc,← sum_add_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro q hq
  have h := credit_step hd he ((erase_subset q U).trans hu) hj
  have hc := rankReserve_pos he ((erase_subset q U).trans hu) j
  rw [add_comm]
  apply le_trans _ h
  apply add_le_add_right
  unfold U at hc ⊢
  rw [div_div,rankReserve,exponent_grandchild hp hq,exponent_child hp]
  rw [rankReserve,exponent_grandchild hp hq] at hc
  exact div_le_div_of_nonneg_left hc.le (by positivity) h0

lemma rankBound_here (he : Target d E) (hp : p ∈ E) (j : ℕ) :
    rising 0 j k * tailProb E (E.erase p) j ≤ rankBound E (E.erase p) j := by
  rw [rankBound,rankReserve,exponent_child hp]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (rising_order (Nat.zero_le _) _ _)
    (tail_pos he (erase_subset p E) _).le)
    (sum_nonneg fun q _ => credit_nonneg he ((erase_subset q _).trans (erase_subset p E)) _)

def sourceBound (E : EdgeSet k) (j : ℕ) := ∑ p ∈ E, rankBound E (E.erase p) j

lemma source_upper (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (hJ : 1 ≤ J) (j : ℕ) :
    source E j ≤ sourceBound E J := by
  rcases le_total j J with h|h
  · apply le_trans (source_mono hk (by omega) he h)
    rw [source,mul_sum]
    exact sum_le_sum fun p hp => rankBound_here he hp _
  rw [source,mul_sum]
  apply sum_le_sum
  intro p hp
  apply le_trans (rankBound_here he hp _)
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    simpa only [Nat.add_sub_cancel] using
      (rankBound_step hd he hp (show 1 < j+1 by omega)).trans ih

lemma source_limit (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    ∃ S : ℝ, 0 < S ∧ Tendsto (source E) atTop (𝓝 S) ∧ (∀ j, source E j ≤ S) := by
  have hb : BddAbove (Set.range (source E)) := by
    refine ⟨sourceBound E 1, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact source_upper hk hd he le_rfl j
  have h := source_mono hk (by omega) he
  exact ⟨⨆ j, source E j,(source_pos hk (by omega) he 0).trans_le (le_ciSup hb 0),
    tendsto_atTop_ciSup h hb,le_ciSup hb⟩

end LateClique
