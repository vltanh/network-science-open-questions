module

public import Entrance.Scale

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Entrance

variable {V : Type} [Fintype V]

/-- Prefix bounds at arbitrarily long times control the sum of squares. See `lem:budget`. -/
theorem squareBudget (c : ℕ → ℝ) (τ t K : ℝ)
    (h : ∀ n (v : ℝ), 1 ≤ v →
      v * (squareSum c n - (τ-t)) ≤ K + ∑ i ∈ range n, c i) :
    ∃ C, IsLUB (Set.range (squareSum c)) C ∧ C ≤ τ-t := by
  have ub : τ-t ∈ upperBounds (Set.range (squareSum c)) := by
    rintro _ ⟨n,rfl⟩
    by_contra! bad
    have hpos : 0 < squareSum c n - (τ-t) := by linarith
    let v := (K + ∑ i ∈ range n, c i) / (squareSum c n - (τ-t))
    have hv : v < max 1 v + 1 := by linarith [le_max_right (1 : ℝ) v]
    have h1 : 1 ≤ max 1 v + 1 := by linarith [le_max_left (1 : ℝ) v]
    exact (not_lt_of_ge (h n _ h1)) ((div_lt_iff₀ hpos).mp hv)
  have lub := isLUB_csSup (Set.range_nonempty (squareSum c)) ⟨τ-t, ub⟩
  exact ⟨_,lub,lub.2 ub⟩

/-- A positive late-maximum event forces vanishing jump mass and equality of drifts. See `thm:identify`. -/
theorem identify (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (B R : Ω → ℝ → ℝ) (M N T : Ω → ℝ) (c : ℕ → ℝ) (τ t C : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hm : Antitone c)
    (hcS : IsLUB (Set.range (squareSum c)) C) (hC : C ≤ τ-t)
    (hb : ∀ ω u, u ∈ Set.Icc (0 : ℝ) 1 → B ω u ≤ M ω)
    (hr : ∀ ω u, u ∈ Set.Icc (0 : ℝ) 1 →
      (τ-t-C)*u + (if T ω ≤ u then c 0 else 0) ≤ R ω u)
    (hn : ∀ ω, IsLUB ((fun u => B ω u - R ω u) '' Set.Icc 0 1) (N ω))
    (hp : μ (late B M T) ≠ 0)
    (hi : MeasureTheory.Integrable M μ) (hj : MeasureTheory.Integrable N μ)
    (he : MeasureTheory.integral μ N = MeasureTheory.integral μ M) :
    τ = t ∧ ∀ i, c i = 0 := by
  have hnon := sub_nonneg.mpr hC
  have hr0 (ω : Ω) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ R ω u := by
    refine le_trans ?_ (hr ω u hu)
    exact add_nonneg (mul_nonneg hnon hu.1) (by split_ifs; exact hc 0; exact le_rfl)
  have lift (ω : Ω) (l : ℝ)
      (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, B ω u - R ω u ≤ l) : N ω ≤ l := by
    refine (hn ω).2 ?_
    rintro _ ⟨u,hu,rfl⟩
    exact h u hu
  have cmp (ω : Ω) : N ω ≤ M ω := by
    apply lift
    exact fun u hu => (sub_le_self _ (hr0 ω u hu)).trans (hb ω u hu)
  have eq := (MeasureTheory.integral_eq_iff_of_ae_le hj hi
    (Filter.Eventually.of_forall cmp)).mp he
  have hit : ∃ ω ∈ late B M T, N ω = M ω := by
    by_contra! h
    exact hp (MeasureTheory.measure_mono_null (fun ω hω => h ω hω)
      (MeasureTheory.ae_iff.mp eq))

  obtain ⟨ω,⟨hT,e,he0,hs⟩,heq⟩ := hit
  have upper : N ω ≤ M ω - min e ((τ-t-C)/2 + c 0) := by
    apply lift
    intro u hu
    by_cases h : u ≤ 1/2
    · have h1 := hs u ⟨hu.1,h⟩
      linarith [hr0 ω u hu, min_le_left e ((τ-t-C)/2+c 0)]
    · have h2 := hr ω u hu
      simp only [show T ω ≤ u from hT.trans (le_of_not_ge h), ↓reduceIte] at h2
      have hn1 := mul_le_mul_of_nonneg_left (le_of_not_ge h) hnon
      linarith [hb ω u hu, min_le_right e ((τ-t-C)/2+c 0)]
  have low : (τ-t-C)/2 + c 0 ≤ 0 := by
    by_contra! h
    linarith [lt_min he0 h]
  have hc0 (i : ℕ) : c i = 0 := by
    linarith [hm (Nat.zero_le i),hc i]
  have zero : C = 0 := by
    have hset : Set.range (squareSum c) = {(0 : ℝ)} := by
      ext x
      simp [squareSum,hc0,eq_comm]
    rw [hset] at hcS
    exact hcS.unique isLUB_singleton
  exact ⟨by linarith [hc0 0],hc0⟩

end Entrance
