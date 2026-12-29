module

public import StarPaths.Iteration

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarPaths

variable {V : Type}

/-- A common mass controls every event. See `lem:comparison`. -/
theorem pointComparison {V : Type} [Fintype V] (p q w : V → ℝ) (C ε : ℝ)
    (hp : mass p univ = 1) (hw : 1-ε ≤ mass w univ)
    (hl : ∀ x, w x ≤ p x) (hu : ∀ x, w x ≤ C*q x)
    (A : Finset V) : mass p A ≤ C * mass q A + ε := by
  have hc : mass w A ≤ C * mass q A := by
    unfold mass
    rw [mul_sum]
    exact sum_le_sum fun x _ => hu x
  have ht : mass p A - mass w A ≤ mass p univ - mass w univ := by
    unfold mass
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ =>
      sub_nonneg.mpr (hl x)
  linarith

private theorem oneWay {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (p q : ∀ n, Ω n → ℝ)
    (hp : ∀ n, mass (p n) univ = 1) (hn : ∀ n x, 0 ≤ p n x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in Filter.atTop,
      ∃ w : Ω n → ℝ, 1-ε ≤ mass w univ ∧ (∀ x, w x ≤ p n x) ∧
        (∀ x, w x ≤ C*q n x))
    (A : ∀ n, Finset (Ω n))
    (ha : Filter.Tendsto (fun n => mass (q n) (A n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => mass (p n) (A n)) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hc⟩ := h (ε/2) (by linarith)
  have hz : Filter.Tendsto (fun n => C * mass (q n) (A n)) Filter.atTop (nhds 0) := by
    simpa using ha.const_mul C
  apply (hc.and (Metric.tendsto_nhds.mp hz (ε/2) (by linarith))).mono
  rintro n ⟨⟨w,hw,hl,hu⟩,hb⟩
  have ht := pointComparison (p n) (q n) w C (ε/2) (hp n) hw hl hu (A n)
  have hm : 0 ≤ mass (p n) (A n) := sum_nonneg fun i _ => hn n i
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hm]
  rw [Real.dist_eq, sub_zero] at hb
  linarith [(abs_lt.mp hb).2]

/-- Mutual contiguity by bounded overlap in both directions. See `thm:transfer`. -/
theorem transfer {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (p q : ∀ n, Ω n → ℝ)
    (hp : ∀ n, mass (p n) univ = 1) (hq : ∀ n, mass (q n) univ = 1)
    (hn : ∀ n x, 0 ≤ p n x ∧ 0 ≤ q n x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in Filter.atTop,
      ∃ w v : Ω n → ℝ, 1-ε ≤ mass w univ ∧ 1-ε ≤ mass v univ ∧
        (∀ x, w x ≤ p n x) ∧ (∀ x, w x ≤ C*q n x) ∧
        (∀ x, v x ≤ q n x) ∧ (∀ x, v x ≤ C*p n x)) :
    contiguous p q := by
  intro A
  constructor
  · refine oneWay q p hq (fun n x => (hn n x).2) ?_ A
    intro ε hε
    obtain ⟨C,hc⟩ := h ε hε
    refine ⟨C, hc.mono ?_⟩
    rintro n ⟨w,v,_,hv,_,_,hl,hu⟩
    exact ⟨v,hv,hl,hu⟩
  · refine oneWay p q hp (fun n x => (hn n x).1) ?_ A
    intro ε hε
    obtain ⟨C,hc⟩ := h ε hε
    refine ⟨C, hc.mono ?_⟩
    rintro n ⟨w,v,hw,_,hl,hu,_,_⟩
    exact ⟨w,hw,hl,hu⟩

end StarPaths
