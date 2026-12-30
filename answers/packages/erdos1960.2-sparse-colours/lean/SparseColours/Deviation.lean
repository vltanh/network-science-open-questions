module

public import SparseColours.Dense
public import SparseColours.Tetra
public import SparseColours.Surplus
public import SparseColours.DeviationLog

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Deviation

open SparseColours.Occ
open Real (exp)

variable {V : Type} [Fintype V] {n m u q k d : ℕ}

open Topology

lemma upper_bound (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u m : ℕ, 1 ≤ u → u ≤ n → 8*m ≤ n →
      failureProb (Fin n) q (u-1) m ≤ (C * earlyRate q n u)^u := by
  apply upper q hq
  intro V _ x hs
  exact surplus_witness q hq x hs

private lemma eventually_small {u : ℕ → ℕ}
    (hs : Tendsto (fun n => (u n:ℝ)/n) atTop (𝓝 0)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (u n:ℝ) ≤ d*n := by
  filter_upwards [eventually_ge_atTop 1,hs.eventually_lt_const hd] with n hn h
  exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp h).le

lemma sharp (q : ℕ) [NeZero q] (hq : 3 ≤ q) {a : ℝ} (ha : 0 < a)
      {u m : ℕ → ℕ} (hu : ∀ᶠ n in atTop, 1 ≤ u n)
      (hsmall : Tendsto (fun n => (u n:ℝ) / n) atTop (𝓝 0))
      (hlarge : q = 3 ∨ Tendsto u atTop atTop)
      (hm : ∀ᶠ n in atTop, a*n ≤ m n ∧ 8*m n ≤ n) :
    Tendsto (fun n =>
      Real.log (failureProb (Fin n) q (u n-1) (m n)) /
        ((u n:ℝ) * Real.log (earlyRate q n (u n)))) atTop (𝓝 1) := by
  have hp : ∀ᶠ n : ℕ in atTop, 0 < earlyRate q n (u n) := by
    filter_upwards [hu,eventually_ge_atTop 1] with n h hn
    exact rate_pos q hn h
  refine log_law hu (rate_zero hq hu hsmall) hp ?_ ?_
  · obtain ⟨C,hC,h⟩ := upper_bound q hq
    refine ⟨C,hC,?_⟩
    filter_upwards [h,hu,hm,eventually_small hsmall one_pos] with n h₁ h₂ h₃ h₄
    rw [one_mul] at h₄
    exact h₁ _ _ h₂ (by exact_mod_cast h₄) h₃.2
  · intro ε hε
    obtain ⟨c,d,hc,hd,hc'⟩ := clique_deviation ha
    obtain ⟨C,D,U,hC,hD,hC'⟩ := dense_deviation q hq ha
      (show 0 < (q:ℝ)*ε by positivity)
    have hx : ∀ᶠ n : ℕ in atTop, q = 3 ∨ U ≤ u n := by
      rcases hlarge with he|he
      · exact Eventually.of_forall (fun _ => Or.inl he)
      exact (he.eventually (eventually_ge_atTop U)).mono fun _ h => Or.inr h
    refine ⟨min c C,lt_min hc hC,?_⟩
    filter_upwards [hu,hm,hc',hC',eventually_small hsmall hd,eventually_small hsmall hD,
      hx,eventually_ge_atTop (U^4),eventually_ge_atTop 4] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hn
    have h₉ : m n ≤ n.choose 2 :=
      (show m n ≤ 1*n by have := h₂.2; omega).trans (many_edges (by omega)).le
    exact two_lower h₁ (by omega) h₈ h₇ hc hC hε (h₃ _ _ h₁ h₅ h₂.1 h₉)
      (fun hi => h₄ _ _ hi h₆ h₂.1 h₉)

theorem sparse_deviation : SparseDeviation where
  upper := upper_bound
  dense := dense_deviation
  cliques := clique_deviation
  sharp := sharp

end SparseColours.Deviation
