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

/-- An explicit entrywise bound from a signed lower bound at the first correlation.
See `cor:pairedRate`. -/
theorem paired_rate (h : Valid X) (hp : Paired (pearson X) p)
    {s : I → ℝ} (hs : Signs s) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hl : ∀ i j, 1 - e ≤ s i * s j * pearson X i j) (t : ℕ) (i j : I) :
    1 - e ^ (2 ^ t : ℕ) ≤ s i * s j * (pearson^[t] (pearson X)) i j := by
  rw [(hp.orbit h.corr t).1]
  exact signed_rate h.corr hs he he' hl t i j

/-- Opposite coordinate vectors yield a stationary paired input with
zero correlations between distinct axes. See `prop:exception`. -/
theorem orthogonal_pairs (J : Type) [Fintype J] [DecidableEq J] [Nontrivial J] :
    Valid (axes J) ∧ pearson (axes J) = axes J ∧ (∃ p, Paired (axes J) p) ∧
      ¬ ∃ s, Signs s ∧ axes J = pattern s := by
  let p : Equiv.Perm (J × Bool) :=
    ⟨fun x => (x.1,!x.2), fun x => (x.1,!x.2), by simp [Function.LeftInverse],
      by simp [Function.RightInverse, Function.LeftInverse]⟩
  have hp : Paired (axes J) p := by
    rintro ⟨i,u⟩ ⟨j,v⟩
    by_cases hij : i = j <;> cases u <;> cases v <;> simp [axes, p, hij]
  have hc : Centered (axes J) := by
    rintro ⟨i,u⟩
    cases u <;> simp [axes, Fintype.sum_prod_type]
  have hg : ∀ i j, cross (axes J) i j = 2 * axes J i j := by
    rintro ⟨i,u⟩ ⟨j,v⟩
    cases u <;> cases v <;>
      simp [cross, axes, Fintype.sum_prod_type, mul_ite] <;>
      by_cases hij : i = j <;> norm_num [hij, eq_comm]
  have hn : ∀ i, mass (axes J) i = 2 := by
    intro i
    rw [mass, hg]
    simp [axes]
  refine ⟨fun i => ?_, ?_, ⟨p,hp⟩, ?_⟩
  · rw [hc.center_eq, hn]
    norm_num
  · rw [hc.same]
    ext i j
    rw [cosine, Matrix.of_apply, hg, hn, hn, Real.mul_self_sqrt (by norm_num)]
    ring
  · rintro ⟨s,hs,he⟩
    obtain ⟨i,j,hij⟩ := exists_pair_ne J
    have he' := congrArg (fun A : Matrix (J × Bool) (J × Bool) ℝ =>
      (A (i,true) (j,true)) ^ 2) he
    simp [axes, pattern, hij, mul_pow, hs _] at he'

end PairedConcor
