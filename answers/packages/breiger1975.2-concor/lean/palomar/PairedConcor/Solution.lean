module

public import PairedConcor.Pearson

public section
open Finset
open PairedConcor

namespace PairedConcorChallenge

variable {D I : Type} [Fintype D] [Fintype I]

theorem stationary_iff {R : Matrix I I ℝ} (h : Corr R) :
    cosine R = R ↔ Stationary R := by
  exact PairedConcor.stationary_iff h

theorem cosine_convergence {R : Matrix I I ℝ} (h : Corr R) :
    ∃ S, Corr S ∧ Stationary S ∧ Geometric (fun t => cosine^[t] R) S := by
  exact PairedConcor.cosine_convergence h

theorem cosine_sign [Nonempty I] {R : Matrix I I ℝ} (h : Corr R) {s : I → ℝ} (hs : Signs s) :
    Geometric (fun t => cosine^[t] R) (pattern s) ↔
      ∃ t : ℕ, ∀ i j, 0 < s i * s j * (cosine^[t] R) i j := by
  exact PairedConcor.cosine_sign h hs

theorem centered_convergence {R : Matrix I I ℝ} (h : Corr R)
    (hc : ∀ t : ℕ, Centered (pearson^[t] R)) :
    (∀ t : ℕ, Valid (pearson^[t] R)) ∧
      ∃ S, Corr S ∧ Centered S ∧ Stationary S ∧ pearson S = S ∧
        Geometric (fun t => pearson^[t] R) S := by
  exact PairedConcor.centered_convergence h hc

theorem paired_convergence {X : Matrix D I ℝ} (h : Valid X)
    {p : Equiv.Perm I} (hp : Paired (pearson X) p) :
    (∀ t : ℕ, Valid (pearson^[t] (pearson X))) ∧
      ∃ S, Corr S ∧ Paired S p ∧ Stationary S ∧ pearson S = S ∧
        Geometric (fun t => pearson^[t] (pearson X)) S := by
  exact PairedConcor.paired_convergence h hp

theorem paired_sign [Nonempty I] {X : Matrix D I ℝ} (h : Valid X)
    {p : Equiv.Perm I} (hp : Paired (pearson X) p) {s : I → ℝ} (hs : Signs s) :
    Geometric (fun t => pearson^[t] (pearson X)) (pattern s) ↔
      ∃ t : ℕ, ∀ i j, 0 < s i * s j * (pearson^[t] (pearson X)) i j := by
  exact PairedConcor.paired_sign h hp hs

theorem paired_blocks {X : Matrix D I ℝ} (h : Valid X)
    {p : Equiv.Perm I} (hp : Paired (pearson X) p) {s : I → ℝ} (hs : Signs s)
    (hl : Geometric (fun t => pearson^[t] (pearson X)) (pattern s)) :
    (∀ i, s (p i) = -s i) ∧ ∑ i, s i = 0 := by
  exact PairedConcor.paired_blocks h hp hs hl

theorem paired_rate {X : Matrix D I ℝ} (h : Valid X)
    {p : Equiv.Perm I} (hp : Paired (pearson X) p) {s : I → ℝ} (hs : Signs s) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hl : ∀ i j, 1 - e ≤ s i * s j * pearson X i j) (t : ℕ) (i j : I) :
    1 - e ^ (2 ^ t : ℕ) ≤ s i * s j * (pearson^[t] (pearson X)) i j := by
  exact PairedConcor.paired_rate h hp hs he he' hl t i j

theorem orthogonal_pairs (J : Type) [Fintype J] [DecidableEq J] [Nontrivial J] :
    Valid (axes J) ∧ pearson (axes J) = axes J ∧ (∃ p, Paired (axes J) p) ∧
      ¬ ∃ s, Signs s ∧ axes J = pattern s := by
  exact PairedConcor.orthogonal_pairs J

end PairedConcorChallenge
