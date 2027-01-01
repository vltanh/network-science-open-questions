module

public import Entrance.Budget

/-! Drift and jump identification from one crossing threshold. -/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

private theorem fewJumps {c : ℕ → ℝ} {C ε : ℝ} {W : ℝ → ℝ}
    (hC : IsLUB (Set.range (squareSum c)) C) (hε : 0 < ε)
    (hw : ∀ m, ∀ᶠ u : ℝ in 𝓝[>] 0,
      Real.exp (-(u * ∑ i ∈ range m, c i)) - (C-squareSum c m)/ε ≤ W u ∧ W u ≤ 1) :
    Tendsto W (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have h : C - (1-z)*ε < C :=
      sub_lt_self _ (mul_pos (sub_pos.mpr hz) hε)
    obtain ⟨_,⟨m,rfl⟩,hm,_⟩ := hC.exists_between h
    have hl : z < 1 - (C-squareSum c m)/ε := by
      rw [lt_sub_comm,div_lt_iff₀ hε]
      linarith
    have ht := (no_prefix_limit c m).sub_const ((C-squareSum c m)/ε)
    filter_upwards [hw m,ht.eventually_const_lt hl] with u hu hlt
    exact hlt.trans_le hu.1
  · intro z hz
    exact (hw 0).mono fun _ h => h.2.trans_lt hz

/-- The normalized crossing bounds determine the compensated drift. See `lem:fixed-drift`. -/
theorem driftAtLevel (c : ℕ → ℝ) (s t τ C d : ℝ) (p R : ℝ → ℝ)
    (H W : ℝ → ℝ → ℝ) (hs : 0 < s) (hd : 0 < d)
    (hC : IsLUB (Set.range (squareSum c)) C)
    (hn : normalizes p (s^2) (2*d*Real.exp (-(s*t))))
    (hr : normalizes R (s^2) (2*d*Real.exp (-(s*(τ-C)))))
    (hh : ∀ ε : ℝ, 0 < ε → normalizes (H ε) (s^2) (2*d*Real.exp (-(s*(τ-C+ε)))))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ m, ∀ᶠ u : ℝ in 𝓝[>] 0,
      Real.exp (-(u * ∑ i ∈ range m, c i)) - (C-squareSum c m)/ε ≤ W ε u ∧ W ε u ≤ 1)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in 𝓝[>] 0, W ε u * H ε u ≤ p u)
    (hhi : ∀ᶠ u : ℝ in 𝓝[>] 0, p u ≤ R u) :
    τ - C = t := by
  have hpos : 0 < 2*d := by positivity
  unfold normalizes at hn hr hh
  apply le_antisymm
  · have h := le_of_tendsto_of_tendsto hn hr (by
      filter_upwards [positiveTime,hhi] with u hu h
      exact div_le_div_of_nonneg_right h (gaussianScale_pos hu _).le)
    have he := Real.exp_le_exp.mp (le_of_mul_le_mul_left h hpos)
    exact le_of_mul_le_mul_left (neg_le_neg_iff.mp he) hs
  · have h : ∀ ε : ℝ, 0 < ε → t ≤ τ-C+ε := by
      intro ε hε
      have hw' := fewJumps hC hε (hw ε hε)
      have h' := le_of_tendsto_of_tendsto (hw'.mul (hh ε hε)) hn (by
        filter_upwards [positiveTime,hlo ε hε] with u hu h
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right h (gaussianScale_pos hu _).le)
      rw [one_mul] at h'
      have he := Real.exp_le_exp.mp (le_of_mul_le_mul_left h' hpos)
      exact le_of_mul_le_mul_left (neg_le_neg_iff.mp he) hs
    simpa only [add_zero] using ge_of_tendsto (atZero.const_add (τ-C)) (positiveTime.mono h)

/-- A late crossing at the observed level excludes every persistent jump. See `thm:fixed-identify`. -/
theorem identifyAtLevel (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B R : Ω → ℝ → ℝ) (M N T : Ω → ℝ) (c : ℕ → ℝ) (τ t C s : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hm : Antitone c)
    (hcS : IsLUB (Set.range (squareSum c)) C) (ha : τ - C = t)
    (hb : ∀ ω u, u ∈ Set.Icc (0:ℝ) 1 → B ω u ≤ M ω)
    (hr : ∀ ω u, u ∈ Set.Icc (0:ℝ) 1 → (if T ω ≤ u then c 0 else 0) ≤ R ω u)
    (hn : ∀ ω, IsLUB ((fun u => B ω u - R ω u) '' Set.Icc 0 1) (N ω))
    (hp : 0 < c 0 → 0 < μ.real (lateCrossing B M T s (c 0))) (hN : Measurable N)
    (hhit : μ.real {ω | s ≤ M ω} ≤ μ.real {ω | s ≤ N ω}) :
    τ = t ∧ ∀ i, c i = 0 := by
  let E := {ω | s ≤ M ω}
  let F := {ω | s ≤ N ω}
  have hr0 (ω : Ω) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 ≤ R ω u := by
    refine le_trans ?_ (hr ω u hu)
    split
    · exact hc 0
    · exact le_rfl
  have cmp (ω : Ω) : N ω ≤ M ω := by
    apply (hn ω).2
    rintro _ ⟨u,hu,rfl⟩
    exact (sub_le_self _ (hr0 ω u hu)).trans (hb ω u hu)
  have sub : F ⊆ E := fun ω h => le_trans h (cmp ω)
  have hd := measureReal_sdiff (μ := μ) sub
    (measurableSet_le (measurable_const (a := s)) hN) (measure_ne_top _ _)
  have hz : c 0 ≤ 0 := by
    by_contra! h0
    have hsub : lateCrossing B M T s (c 0) ⊆ E \ F := by
      rintro ω ⟨hT,hM,hM',e,he,hgap⟩
      refine ⟨hM.le,?_⟩
      have hb' : N ω ≤ max (s-e) (M ω - c 0) := by
        apply (hn ω).2
        rintro _ ⟨u,hu,rfl⟩
        rcases le_or_gt u (1/2) with h|h
        · exact le_trans ((sub_le_self _ (hr0 ω u hu)).trans
            (hgap u ⟨hu.1,h⟩)) (le_max_left _ _)
        · have hr' := hr ω u hu
          rw [ite_eq_left (hT.trans h.le)] at hr'
          exact le_trans (sub_le_sub (hb ω u hu) hr') (le_max_right _ _)
      exact (hb'.trans_lt (max_lt (by linarith) (by linarith))).not_ge
    have h := (hp h0).trans_le (measureReal_mono hsub (measure_ne_top _ _))
    rw [hd] at h
    exact (sub_nonpos.mpr hhit).not_gt h
  have hall (i : ℕ) : c i = 0 :=
    le_antisymm ((hm (Nat.zero_le i)).trans hz) (hc i)
  have hzero : C = 0 := by
    have hset : Set.range (squareSum c) = {(0:ℝ)} := by
      ext x
      simp [squareSum,hall,eq_comm]
    rw [hset] at hcS
    exact hcS.unique isLUB_singleton
  exact ⟨by simpa [hzero] using ha,hall⟩

end Entrance
