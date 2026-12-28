module

public import BisectionBounds.Defs

@[expose] public section
open Finset
noncomputable section

namespace BisectionBounds

private lemma orient {n : ℕ} (s u : Vec) (hs : Balanced n s)
    (z : ℝ) (hz : z ≤ (inn n u 1) ^ 2 + (inn n u s) ^ 2) :
    ∃ t, Balanced n t ∧ z ≤ (inn n u 1 + inn n u t) ^ 2 ∧
      z ≤ (inn n u 1) ^ 2 + (inn n u t) ^ 2 := by
  by_cases h : z ≤ (inn n u 1 + inn n u s) ^ 2
  · exact ⟨s, hs, h, hz⟩
  refine ⟨-s, ⟨fun j hj => ?_, ?_⟩, ?_⟩
  · simpa using hs.1 j hj
  · simp [hs.2]
  · have hneg : inn n u (-s) = -inn n u s := by simp [inn]
    rw [hneg]
    constructor <;> nlinarith

/-- Equal splitting realizes both row caps. See `lem:split`. -/
theorem splitRows (n : ℕ) (E : Energy) (F : Frame n E) (z : Vec) (hn : 0 < n) :
    Rows F z ↔ Split F (fun i => z i / (2 * n)) := by
  have h : 0 < (n : ℝ) := by positivity
  have h2 : 0 < 2 * (n : ℝ) := by positivity
  have hmul (i : ℕ) : 2 * n * (z i / (2 * n)) = z i := by field_simp
  have hsum : (∑ i ∈ range n, z i / (2 * n)) = 1 ↔
      (∑ i ∈ range n, z i) = 2 * (n : ℝ) := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_eq_iff h2.ne', one_mul]
  constructor
  · rintro ⟨hrows, htot⟩
    refine ⟨fun i hi => ?_, hsum.mpr htot⟩
    obtain ⟨hz, hu, s, hs, hv⟩ := hrows i hi
    refine ⟨div_nonneg hz h2.le, ?_, ?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ h2]
      linarith
    · simp only [hmul]
      exact orient s (F.u i) hs _ hv
  · rintro ⟨hrows, htot⟩
    refine ⟨fun i hi => ?_, hsum.mp htot⟩
    obtain ⟨hz, hu, s, hs, _, hv⟩ := hrows i hi
    rw [← mul_div_assoc, div_le_iff₀ h2] at hu
    rw [hmul] at hv
    exact ⟨hmul i ▸ mul_nonneg h2.le hz, by linarith, s, hs, hv⟩

lemma topHalf (m : ℕ) (u : Vec) :
    ∃ S ⊆ range (2 * m), S.card = m ∧
      ∀ T ⊆ range (2 * m), T.card = m → ∑ j ∈ T, u j ≤ ∑ j ∈ S, u j := by
  obtain ⟨S, hS, hmax⟩ := exists_max_image ((range (2 * m)).powersetCard m)
    (fun T => ∑ j ∈ T, u j) (powersetCard_nonempty.mpr (by rw [card_range]; omega))
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
  exact ⟨S, hs, hc, fun T ht htc => hmax T (mem_powersetCard.mpr ⟨ht, htc⟩)⟩

/-- The rectangular first cap follows for every equal split. See `lem:rectangle`. -/
theorem rectangle (m : ℕ) (E : Energy) (F : Frame (2 * m) E) (w : Vec)
    (k : ℕ) (hk : k ≤ 2 * m) (hw : ∀ i < k, 2 * w i ≤ 1) :
    ∃ S ⊆ range (2 * m), S.card = m ∧
      ∑ i ∈ range k, w i ≤ ∑ j ∈ S, ∑ i ∈ range k, F.u i j ^ 2 := by
  let u : Vec := fun j => ∑ i ∈ range k, F.u i j ^ 2
  obtain ⟨S, hs, hc, htop⟩ := topHalf m u
  refine ⟨S, hs, hc, ?_⟩
  have hcomp := htop (range (2 * m) \ S) sdiff_subset
    (by rw [card_sdiff_of_subset hs, card_range, hc]; omega)
  have htotal : ∑ j ∈ range (2 * m), u j = k := by
    unfold u
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ range k, (1 : ℝ) := sum_congr rfl fun i hi =>
        F.unit i (lt_of_lt_of_le (mem_range.mp hi) hk)
      _ = k := by simp
  have hw' : 2 * ∑ i ∈ range k, w i ≤ k := by
    rw [mul_sum]
    simpa using sum_le_sum (s := range k) (fun i hi => hw i (mem_range.mp hi))
  change ∑ i ∈ range k, w i ≤ ∑ j ∈ S, u j
  linarith [sum_sdiff (f := u) hs]

end BisectionBounds
