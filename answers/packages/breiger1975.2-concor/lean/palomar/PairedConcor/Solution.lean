module

public import PairedConcor.Sharp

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

theorem balanced_step [Nonempty I] {R : Matrix I I ℝ} (h : Corr R)
    {s : I → ℝ} (hs : Signs s) (hb : ∑ i, s i = 0)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hg : 0 ≤ 7*d^2 + 10*d - 1)
    (hl : ∀ i j, d ≤ s i * s j * R i j) :
    Valid R ∧ ∀ i j, balancedFloor d ≤ s i * s j * pearson R i j := by
  exact PairedConcor.balanced_step h hs hb hd hu hg hl

theorem balanced_convergence [Nonempty I] {R : Matrix I I ℝ} (h : Corr R)
    {s : I → ℝ} (hs : Signs s) (hb : ∑ i, s i = 0)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hg : 0 < 11*d^2 + 6*d - 1)
    (hl : ∀ i j, d ≤ s i * s j * R i j) :
    (∀ t : ℕ, Valid (pearson^[t] R)) ∧ Geometric (fun t => pearson^[t] R) (pattern s) := by
  exact PairedConcor.balanced_convergence h hs hb hd hu hg hl

theorem balanced_sharp {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    ∃ (R : Matrix (Fin 4) (Fin 4) ℝ) (s : Fin 4 → ℝ),
      Corr R ∧ Valid R ∧ Signs s ∧ (∑ i, s i = 0) ∧
      (∀ i j, d ≤ s i * s j * R i j) ∧ s 0 * s 1 * pearson R 0 1 = balancedFloor d := by
  exact PairedConcor.balanced_sharp hd hu

theorem balanced_obstruction {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    (hg : 11*d^2 + 6*d - 1 < 0) :
    ∃ (R : Matrix (Fin 4) (Fin 4) ℝ) (s : Fin 4 → ℝ),
      Corr R ∧ Valid R ∧ Signs s ∧ (∑ i, s i = 0) ∧
      (∀ i j, d ≤ s i * s j * R i j) ∧ s 0 * s 1 * pearson R 0 1 < d := by
  exact PairedConcor.balanced_obstruction hd hu hg

theorem balanced_boundary [Nonempty I] {R : Matrix I I ℝ} (h : Corr R)
    {s : I → ℝ} (hs : Signs s) (hb : ∑ i, s i = 0)
    {d : ℝ} (hd : 0 < d) (hu : d < 1) (hg : 0 ≤ 11*d^2 + 6*d - 1)
    (hl : ∀ i j, d ≤ s i * s j * R i j) :
    (∀ i j, d < s i * s j * pearson (pearson R) i j) ∧
      (∀ t : ℕ, Valid (pearson^[t] R)) ∧ Geometric (fun t => pearson^[t] R) (pattern s) := by
  exact PairedConcor.balanced_boundary h hs hb hd hu hg hl

end PairedConcorChallenge
