module

public import Entrance.Observed

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

variable {n : ℕ} {x : Fin n → ℝ} {q : ℝ}

private theorem ranked_nonneg (hx : ∀ i, 0 < x i) (i : ℕ) : 0 ≤ ranked x i := by
  unfold ranked
  split
  · exact (hx _).le
  · exact le_rfl

private theorem ranked_antitone (hx : ∀ i, 0 < x i) : Antitone (ranked x) := by
  intro i j hij
  by_cases hj : j < n
  · have hi := hij.trans_lt hj
    rw [ranked, dite_eq_left hj, ranked, dite_eq_left hi]
    exact Tuple.antitone_sortDesc x (Fin.le_def.mpr hij)
  · rw [ranked, dite_eq_right hj]
    exact ranked_nonneg hx i

/-- The first sorted weight is the maximum of the original row. -/
theorem ranked_zero (hx : ∀ i, 0 < x i) : ranked x 0 = largest x := by
  unfold largest
  apply le_antisymm
  · apply le_max'
    unfold ranked
    split
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    · exact mem_insert_self _ _
  · apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ranked_nonneg hx 0
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, rfl⟩ := (Tuple.sortDesc x).surjective i
    have h := ranked_antitone hx (Nat.zero_le j.val)
    rw [ranked, dite_eq_left j.isLt] at h
    exact h

private theorem prefixCubes (hx : ∀ i, 0 < x i) (hq : 0 < q) (m : ℕ) :
    ∑ i ∈ range m, (q * ranked x i)^3 ≤ scaledCubic x q := by
  have he : ∑ i ∈ range n, (q * ranked x i)^3 = scaledCubic x q := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (q * ranked x i)^3) n]
    simp only [ranked, Fin.isLt, dite_true, Fin.eta]
    exact (Equiv.sum_comp (Tuple.sortDesc x) (fun i => (q*x i)^3)).trans (scaledMoment 3 x q)
  rw [← he]
  rcases le_total m n with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun i _ _ => pow_nonneg (mul_nonneg hq.le (ranked_nonneg hx i)) _)
  · refine le_of_eq (sum_subset (range_mono h) ?_).symm
    intro i _ hi
    simp [ranked, mt mem_range.mpr hi]

private theorem ranked_bound (hx : ∀ i, 0 < x i) (hq : 0 < q) (i : ℕ) :
    q * ranked x i ≤ 1 + scaledCubic x q := by
  have hc : (q * ranked x i)^3 ≤ scaledCubic x q :=
    le_trans (single_le_sum (f := fun j => (q * ranked x j)^3)
      (fun j _ => pow_nonneg (mul_nonneg hq.le (ranked_nonneg hx j)) _)
      (mem_range.mpr (Nat.lt_succ_self i))) (prefixCubes hx hq (i+1))
  rcases le_total (q * ranked x i) 1 with hl | hl
  · linarith [pow_nonneg (mul_nonneg hq.le (ranked_nonneg hx i)) 3]
  · linarith [le_self_pow₀ hl (show (3:ℕ) ≠ 0 by decide)]

private def pack (x : Fin n → ℝ) (q : ℝ) : ℝ × ℝ × (ℕ → ℝ) :=
  (residualDrift x q, scaledCubic x q, fun i => q * ranked x i)

private def box (M : ℝ) : Set (ℝ × ℝ × (ℕ → ℝ)) :=
  Set.Icc (-M) M ×ˢ Set.Icc 0 M ×ˢ {c : ℕ → ℝ | ∀ i, c i ∈ Set.Icc 0 (1+M)}

private theorem pack_mem (hx : ∀ i, 0 < x i) (hq : 0 < q) {M : ℝ}
    (hb : |residualDrift x q| + scaledCubic x q ≤ M) : pack x q ∈ box M := by
  have hc : 0 ≤ scaledCubic x q := by
    unfold scaledCubic
    rw [← scaledMoment]
    exact sum_nonneg (fun i _ => (pow_pos (mul_pos hq (hx i)) _).le)
  have hM : scaledCubic x q ≤ M := by linarith [abs_nonneg (residualDrift x q)]
  have hd : |residualDrift x q| ≤ M := by linarith
  exact ⟨abs_le.mp hd, ⟨hc, hM⟩, fun i =>
    ⟨mul_nonneg hq.le (ranked_nonneg hx i),
      (ranked_bound hx hq i).trans (add_le_add_right hM 1)⟩⟩

/-- Every subsequence has a convergent profile with the limiting cubic budget.
See `lem:extract-weights`. -/
theorem extractWeights (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (hx : ∀ n i, 0 < x n i) (hq : ∀ n, 0 < q n) (hb : ScaleBounded N x q)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ), StrictMono ψ ∧ Profile N x q (φ ∘ ψ) τ b c := by
  obtain ⟨M, hM⟩ := hb
  let f := fun k => pack (x (φ k)) (q (φ k))
  have hf : ∀ᶠ k in atTop, f k ∈ box M := by
    filter_upwards [hφ.tendsto_atTop.eventually hM] with k hk
    exact pack_mem (hx _) (hq _) hk
  have hbox : IsCompact (box M) := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_pi_infinite (fun _ => isCompact_Icc)))
  obtain ⟨⟨τ, b, c⟩, hbox', ψ, hψ, hlim⟩ := hbox.tendsto_subseq' hf.frequently
  let ρ := φ ∘ ψ
  have hw : ∀ i, Tendsto (fun k => q (ρ k) * ranked (x (ρ k)) i) atTop (𝓝 (c i)) :=
    tendsto_pi_nhds.mp hlim.snd_nhds.snd_nhds
  have hc : ∀ i, 0 ≤ c i := fun i => (hbox'.2.2 i).1
  have h3 : ∀ i, 0 ≤ c i ^ 3 := fun i => pow_nonneg (hc i) _
  have hs : ∀ m, ∑ i ∈ range m, c i ^ 3 ≤ b := by
    intro m
    have hp := tendsto_finsetSum (range m) (fun i _ => (hw i).pow 3)
    exact le_of_tendsto_of_tendsto' hp hlim.snd_nhds.fst_nhds
      (fun k => prefixCubes (hx (ρ k)) (hq (ρ k)) m)
  refine ⟨ψ, τ, b, c, hψ, hlim.fst_nhds, hlim.snd_nhds.fst_nhds, hw, hc, ?_,
    summable_of_sum_range_le h3 hs, Real.tsum_le_of_sum_range_le h3 hs⟩
  intro i j hij
  exact le_of_tendsto_of_tendsto' (hw j) (hw i) (fun k =>
    mul_le_mul_of_nonneg_left (ranked_antitone (hx (ρ k)) hij) (hq (ρ k)).le)

end Entrance
