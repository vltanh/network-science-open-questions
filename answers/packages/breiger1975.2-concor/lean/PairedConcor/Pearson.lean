module

public import PairedConcor.Signs

@[expose] public section
open Finset Filter Topology
open scoped Matrix
noncomputable section

namespace PairedConcor

variable {I : Type} [Fintype I] {R : Matrix I I ℝ}

variable {D : Type} [Fintype D] {X : Matrix D I ℝ} {p : Equiv.Perm I}

omit [Fintype I] in
lemma Valid.corr (h : Valid X) : Corr (pearson X) := cosine_corr h

lemma Centered.center_eq (hc : Centered R) : center R = R := by
  ext i j
  simp [center, hc j]

lemma Centered.same (hc : Centered R) : pearson R = cosine R := by
  rw [pearson, hc.center_eq]

lemma Centered.valid (hc : Centered R) (h : Corr R) : Valid R := by
  intro i
  rw [hc.center_eq]
  exact h.pos i

lemma Paired.centered (hp : Paired R p) (h : Corr R) : Centered R := by
  intro i
  have he := Equiv.sum_comp p (fun k => R k i)
  have hr : ∀ k, R (p k) i = -R k i :=
    fun k => by rw [h.symm (p k) i, hp, h.symm i k]
  simp only [hr, sum_neg_distrib] at he
  linarith

lemma Paired.cos (hp : Paired R p) : Paired (cosine R) p := by
  intro k i
  simp [cosine, mass_eq, cross, hp _ i, mul_neg, sum_neg_distrib, neg_div]

lemma Paired.orbit (hp : Paired R p) (h : Corr R) (t : ℕ) :
    (pearson^[t] R = cosine^[t] R) ∧ Paired (pearson^[t] R) p := by
  induction t with
  | zero => exact ⟨rfl,hp⟩
  | succ t ih =>
    have hc := ih.2.centered (ih.1.symm ▸ h.iter t)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc.same]
    exact ⟨congrArg cosine ih.1, ih.2.cos⟩

lemma Paired.persistent (hp : Paired R p) (h : Corr R) (t : ℕ) :
    Centered (pearson^[t] R) := by
  obtain ⟨he,ht⟩ := hp.orbit h t
  exact ht.centered (he.symm ▸ h.iter t)

lemma Paired.limit (hp : Paired R p) (h : Corr R) {S : Matrix I I ℝ}
    (hl : Geometric (fun t => pearson^[t] R) S) : Paired S p := by
  intro k i
  have he : Tendsto (fun t => (pearson^[t] R) k (p i)) atTop (𝓝 (S k (p i))) := hl.1 k (p i)
  simp only [(hp.orbit h _).2 k i] at he
  exact tendsto_nhds_unique he (hl.1 k i).neg

/-- Persistent centering identifies the Pearson and cosine orbits.
See `thm:centered`. -/
theorem centered_convergence (h : Corr R) (hc : ∀ t : ℕ, Centered (pearson^[t] R)) :
    (∀ t : ℕ, Valid (pearson^[t] R)) ∧
      ∃ S, Corr S ∧ Centered S ∧ Stationary S ∧ pearson S = S ∧
        Geometric (fun t => pearson^[t] R) S := by
  have he : ∀ t : ℕ, pearson^[t] R = cosine^[t] R := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (hc t).same, ih]
  obtain ⟨S,hs,hstat,hl⟩ := cosine_convergence h
  simp only [← he] at hl
  have hc' : Centered S := by
    intro i
    have hl' : Tendsto (fun t => ∑ k, (pearson^[t] R) k i) atTop (𝓝 (∑ k, S k i)) :=
      tendsto_finsetSum univ fun k _ => hl.1 k i
    simp only [hc _ i] at hl'
    exact tendsto_nhds_unique hl' tendsto_const_nhds
  exact ⟨fun t => (hc t).valid ((he t).symm ▸ h.iter t), S, hs, hc', hstat,
    hc'.same.trans ((stationary_iff hs).mpr hstat), hl⟩

/-- For rectangular data with paired first correlations the full Pearson
iteration is well defined and converges geometrically. See `thm:paired`. -/
theorem paired_convergence (h : Valid X) (hp : Paired (pearson X) p) :
    (∀ t : ℕ, Valid (pearson^[t] (pearson X))) ∧
      ∃ S, Corr S ∧ Paired S p ∧ Stationary S ∧ pearson S = S ∧
        Geometric (fun t => pearson^[t] (pearson X)) S := by
  obtain ⟨hv,S,hs,_,ht,he,hl⟩ := centered_convergence h.corr (hp.persistent h.corr)
  exact ⟨hv,S,hs,hp.limit h.corr hl,ht,he,hl⟩

/-- A finite exact test for each sign limit in the paired class.
See `thm:pairedSign`. -/
theorem paired_sign [Nonempty I] (h : Valid X)
    (hp : Paired (pearson X) p) {s : I → ℝ} (hs : Signs s) :
    Geometric (fun t => pearson^[t] (pearson X)) (pattern s) ↔
      ∃ t : ℕ, ∀ i j, 0 < s i * s j * (pearson^[t] (pearson X)) i j := by
  simp only [(hp.orbit h.corr _).1]
  exact cosine_sign h.corr hs

/-- Any sign limit within the paired class assigns opposite signs to
partners. See `cor:blocks`. -/
theorem paired_blocks (h : Valid X)
    (hp : Paired (pearson X) p) {s : I → ℝ} (hs : Signs s)
    (hl : Geometric (fun t => pearson^[t] (pearson X)) (pattern s)) :
    (∀ i, s (p i) = -s i) ∧ ∑ i, s i = 0 := by
  have ht := hp.limit h.corr hl
  have he : ∀ i, s (p i) = -s i := by
    intro i
    have hn : s i ≠ 0 := by intro hz; simpa [hz] using hs i
    apply mul_left_cancel₀ hn
    rw [mul_neg]
    exact ht i i
  have hu := Equiv.sum_comp p s
  simp only [he, sum_neg_distrib] at hu
  exact ⟨he, by linarith⟩

end PairedConcor
