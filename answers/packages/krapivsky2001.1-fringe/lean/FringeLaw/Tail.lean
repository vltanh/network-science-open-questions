module

public import FringeLaw.Process

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace FringeLaw

lemma survival_nonneg (k : ℕ) {n : ℕ} (x : State n) : 0 ≤ survival k x := by
  induction k generalizing n with
  | zero => simp [survival]
  | succ k ih =>
    rw [survival, transfer]
    exact div_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (rate_pos (x i)).le (ih (jump x i))) (denom_pos x).le

lemma tail_nonneg (k : ℕ) : 0 ≤ tail k := survival_nonneg _ _

/-- The tail sum is at most four thirds. See `thm:mean`. -/
theorem integrable :
    Summable tail ∧ ∑' k, tail k ≤ 4 / 3 := by
  have bound : ∀ m, ∑ k ∈ range m, tail k ≤ 4 / 3 := by
    intro m
    have hm := horizon m (n := 1) (fun _ => 0)
    have he : (1 : ℝ) + 4 / 3 * stock (n := 1) (fun _ => 0) = 4 / 3 := by
      norm_num [stock, credit]
    exact hm.trans_eq he
  have hs := summable_of_sum_range_le tail_nonneg bound
  exact ⟨hs, hs.tsum_le_of_sum_range_le bound⟩

lemma tail_hazard (k : ℕ) : 0 ≤ mass k ∧ ((k : ℝ) + 1) * mass k ≤ 7 * tail k := by
  simpa only [mass, tail, Nat.cast_one, add_comm (1 : ℝ) (k : ℝ)] using
    hazard k (n := 1) (fun _ => 0)

/-- Stopping has a normalized distribution on positive sizes. See `thm:law`. -/
theorem distribution :
    (∀ k, 0 ≤ mass k) ∧ HasSum mass 1 := by
  have hn : ∀ k, 0 ≤ mass k := fun k => (tail_hazard k).1
  refine ⟨hn, (hasSum_iff_tendsto_nat_of_nonneg hn _).2 ?_⟩
  have hzero : tail 0 = 1 := rfl
  have hsum (m : ℕ) : ∑ k ∈ range m, mass k = 1 - tail m := by
    unfold mass
    have hh := sum_range_sub tail m
    rw [hzero] at hh
    rw [sum_sub_distrib] at hh ⊢
    linarith
  simp_rw [hsum]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub integrable.1.tendsto_atTop_zero

/-- A nonnegative summable decreasing sequence is little-oh of the reciprocal index. See `lem:decay`. -/
theorem monotoneDecay (b : ℕ → ℝ) (hn : ∀ k, 0 ≤ b k)
    (hd : Antitone b) (hs : Summable b) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * b k) atTop (𝓝 0) := by
  have h := hs.hasSum.tendsto_sum_nat
  have lim : Tendsto (fun k => 2 * (∑ i ∈ Ico (k/2) (k+1), b i)) atTop (𝓝 0) := by
    have sub (k : ℕ) := sum_Ico_eq_sub b (m := k/2) (n := k+1) (by omega)
    simp_rw [sub]
    have h' := (h.comp (tendsto_add_atTop_nat 1)).sub
      (h.comp (Nat.tendsto_div_const_atTop (n := 2) (by decide)))
    simpa [Function.comp_def] using h'.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro k
    exact mul_nonneg (by positivity) (hn k)
  intro k
  have le : k+1 ≤ 2 * (k+1-k/2) := by omega
  have h0 : (k : ℝ)+1 ≤ 2 * (↑(k+1-k/2) : ℝ) := by exact_mod_cast le
  calc
    _ ≤ 2 * (↑(k+1-k/2) : ℝ) * b k := mul_le_mul_of_nonneg_right h0 (hn k)
    _ = 2 * ∑ _i ∈ Ico (k/2) (k+1), b k := by
      simp [Nat.card_Ico, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
      hd (Nat.le_of_lt_succ (mem_Ico.mp hi).2)) (by norm_num)

/-- The exact size probabilities have zero limit after square scaling. See `thm:nosquare`. -/
theorem noSquare :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1)^2 * mass k) atTop (𝓝 0) := by
  have ha : Antitone tail := antitone_nat_of_succ_le fun k =>
    sub_nonneg.mp (tail_hazard k).1
  have hh := monotoneDecay tail tail_nonneg ha integrable.1
  have lim : Tendsto (fun k : ℕ => 7 * (((k : ℝ)+1) * tail k)) atTop (𝓝 0) := by
    simpa using hh.const_mul 7
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro k
    exact mul_nonneg (sq_nonneg _) (distribution.1 k)
  intro k
  dsimp
  rw [sq, mul_assoc, mul_left_comm (7 : ℝ)]
  exact mul_le_mul_of_nonneg_left (tail_hazard k).2 (by positivity)

end FringeLaw
