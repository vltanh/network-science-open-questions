module

public import ScoreOrbits.Exchanges

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreOrbits



/-- A one-sided likelihood bound controls total variation. See `lem:excess`. -/
theorem excess {I : Type} [Fintype I] (q u : I → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (hu : ∀ i, 0 ≤ u i) (hp : ∑ i, u i = 1) (hq : ∑ i, q i = 1)
    (hm : ∀ i, q i ≤ (1+d) * u i) :
    distance u q ≤ d := by
  have hi : ∀ i, max (u i - q i) 0 ≤ (1+d) * u i - q i := by
    intro i
    apply max_le
    · linarith [mul_nonneg hd (hu i)]
    · linarith [hm i]
  calc
    distance u q ≤ ∑ i, ((1+d) * u i - q i) := sum_le_sum (fun i _ => hi i)
    _ = d := by rw [sum_sub_distrib, ← mul_sum, hp, hq]; ring

private theorem splitCost {I : Type} [Fintype I] (r u q : I → ℝ) :
    distance r q ≤ distance r u + distance u q := by
  unfold distance
  rw [← sum_add_distrib]
  refine sum_le_sum (fun i _ => max_le ?_ ?_)
  · linarith [le_max_left (r i-u i) 0, le_max_left (u i-q i) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

private theorem restrictCost {I : Type} [Fintype I] (r q : I → ℝ) (E : Finset I) :
    (∑ i ∈ E, (r i - q i)) ≤ distance r q := by
  calc
    _ ≤ ∑ i ∈ E, max (r i - q i) 0 := sum_le_sum (fun _ _ => le_max_left _ _)
    _ ≤ distance r q := sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun _ _ _ => le_max_right _ _)

/-- An event rare inside score fibres gives a lower bound against every score reweighting. See `thm:lower`. -/
theorem lower {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]
    (f : I → S) (w : S → ℝ) (E : Finset I) (q u r : I → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, r i = w (f i) * q i)
    (he : ∀ s, (∑ i ∈ E with f i = s, q i) ≤ b * ∑ i with f i = s, q i) :
    (∑ i ∈ E, (u i - q i)) ≤ distance u r + b * distance r u + b * distance u q := by
  have fib : ∀ s, (∑ i ∈ E with f i = s, (r i - q i)) ≤
      b * ∑ i with f i = s, max (r i - q i) 0 := by
    intro s
    have hh : ∀ i, f i = s → r i - q i = (w s - 1)*q i := by
      intro i hi
      rw [hw, hi, sub_mul, one_mul]
    calc
      _ ≤ ∑ i ∈ E with f i = s, max (w s - 1) 0 * q i := by
        apply sum_le_sum
        intro i hi
        rw [hh i (mem_filter.mp hi).2]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hq i)
      _ ≤ max (w s - 1) 0 * (b * ∑ i with f i = s, q i) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (he s) (le_max_right _ _)
      _ = b * ∑ i with f i = s, max (r i - q i) 0 := by
        rw [mul_left_comm, mul_sum (univ.filter (fun i => f i = s))]
        congr 1
        apply sum_congr rfl
        intro i hi
        rw [hh i (mem_filter.mp hi).2, max_mul_of_nonneg _ _ (hq i), zero_mul]
  have h := sum_le_sum (s := univ) (fun s _ => fib s)
  rw [← mul_sum, sum_fiberwise E f, sum_fiberwise univ f] at h
  have hm := mul_le_mul_of_nonneg_left (splitCost r u q) hb
  have h' := restrictCost u r E
  change (∑ i ∈ E, (r i - q i)) ≤ b * distance r q at h
  rw [sum_sub_distrib] at h' h ⊢
  linarith

end ScoreOrbits
