module

public import TreeDegrees.Tail

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

variable {a : ℕ}

private lemma adjust (S : Finset (Neighbors a)) (μ : Neighbors a → ℝ)
    (u d : ℝ) (hp : ∀ i ∈ S, 0 ≤ μ i) (hu : 0 ≤ u) (hl : u ≤ d)
    (hs : u + ∑ i ∈ S, μ i ≤ (S.card + 1 : ℝ) * d)
    (F : ℝ[X]) (hF : Good F) (k : ℕ) :
    ∃ ν : Neighbors a → ℝ, (∀ i ∈ S, 0 ≤ ν i) ∧ (∑ i ∈ S, ν i ≤ S.card * d) ∧
      cdf ((X + C u) * ((∏ i ∈ S, (X + C (μ i))) * F)) k ≤
        cdf ((X + C d) * ((∏ i ∈ S, (X + C (ν i))) * F)) k := by
  by_cases h : ∀ i ∈ S, μ i ≤ d
  · exact ⟨μ, hp, by simpa using sum_le_sum h,
      raiseOne (hF.extendMany S μ hp) hu hl k⟩
  push Not at h
  obtain ⟨j, hj, hh⟩ := h
  let ν := Function.update μ j (u + μ j - d)
  have hν : ν j = u + μ j - d := by simp [ν]
  have hrest (i) (hi : i ∈ S.erase j) : ν i = μ i :=
    Function.update_of_ne (mem_erase.mp hi).1 _ _
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i = j
    · rw [h, hν]
      linarith
    · rw [hrest i (mem_erase.mpr ⟨h, hi⟩)]
      exact hp i hi
  · rw [← add_sum_erase S ν hj, hν, sum_congr rfl hrest]
    rw [← add_sum_erase S μ hj] at hs
    linarith
  · rw [← mul_prod_erase S (fun i => X + C (μ i)) hj,
        ← mul_prod_erase S (fun i => X + C (ν i)) hj,
        hν, mul_assoc (X + C (μ j)), mul_assoc (X + C (u + μ j - d))]
    have hprod : (∏ i ∈ S.erase j, (X + C (ν i))) =
        ∏ i ∈ S.erase j, (X + C (μ i)) := prod_congr rfl fun i hi => by rw [hrest i hi]
    rw [hprod]
    exact balancePair (hF.extendMany _ μ fun _ hi => hp _ (mem_of_mem_erase hi)) hu hl hh.le k

private lemma balanceAll (S : Finset (Neighbors a)) (μ : Neighbors a → ℝ) (d : ℝ)
    (hp : ∀ i ∈ S, 0 ≤ μ i) (hd : 0 ≤ d) (hsum : ∑ i ∈ S, μ i ≤ S.card * d)
    (F : ℝ[X]) (hF : Good F) (k : ℕ) :
    cdf ((∏ i ∈ S, (X + C (μ i))) * F) k ≤ cdf (bin S.card d * F) k := by
  induction S using Finset.strongInductionOn generalizing μ F with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp [bin]
    obtain ⟨i, hi, hl⟩ := exists_le_of_sum_le (f := μ) (g := fun _ => d) h
      (by simpa using hsum)
    have ht : μ i + ∑ j ∈ S.erase i, μ j ≤ ((S.erase i).card + 1 : ℝ) * d := by
      rw [add_sum_erase S μ hi, ← Nat.cast_add_one, card_erase_add_one hi]
      exact hsum
    obtain ⟨ν, hν, hsum', hstep⟩ := adjust (S.erase i) μ (μ i) d
      (fun _ hj => hp _ (mem_of_mem_erase hj)) (hp i hi) hl ht F hF k
    rw [← mul_prod_erase S (fun j => X + C (μ j)) hi, mul_assoc]
    apply hstep.trans
    rw [mul_left_comm, ← card_erase_add_one hi]
    have hrec := ih (S.erase i) (erase_ssubset hi) ν hν hsum'
      ((X + C d) * F) (hF.extend hd)
    simpa only [bin, pow_succ, mul_assoc] using hrec

/-- Balancing nonnegative factor parameters increases every lower tail. See `lem:smoothing`. -/
theorem smoothing (a : ℕ) (S : Finset (Neighbors a)) (μ : Neighbors a → ℝ)
    (d : ℝ) (hp : ∀ i ∈ S, 0 ≤ μ i) (hd : 0 ≤ d)
    (hsum : ∑ i ∈ S, μ i ≤ S.card * d) (k : ℕ) :
    cdf (∏ i ∈ S, (X + C (μ i))) k ≤ cdf (bin S.card d) k := by
  simpa using balanceAll S μ d hp hd hsum 1 good_one k

end TreeDegrees
