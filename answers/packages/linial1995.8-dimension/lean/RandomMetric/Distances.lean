module

public import RandomMetric.Peaks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RandomMetric

variable {V : Type}

variable {C J : Type} [Fintype J] [Nonempty J]
    {G : V → V → Prop} {c : V → C} {s : V → J → ℝ}

private theorem peakLower (h : Code G c s) (u x : V) :
    -(1/2) ≤ peak c s u (feature c s x) := by
  obtain ⟨he, _, hn⟩ := peaks G c s h u x
  by_cases hx : x = u
  · rw [he hx]
    norm_num
  exact (hn hx).1

private theorem rangeBound (h : Code G c s) (u v x : V) (hc : c u ≠ c v) :
    peak c s u (feature c s x) - peak c s v (feature c s x) ≤ 1 := by
  obtain ⟨he, _, hn⟩ := peaks G c s h u x
  by_cases hx : x = u
  · subst x
    rw [he rfl, (peaks G c s h v u).2.1 hc]
    simp
  linarith only [(hn hx).2, peakLower h v x]

private theorem edgeBound (h : Code G c s) {x y u v : V} (hxy : G x y)
    (hc : c u ≠ c v) (hg : ¬ G u v) :
    peak c s u (feature c s x) - peak c s v (feature c s x) -
    (peak c s u (feature c s y) - peak c s v (feature c s y)) ≤ 1 := by
  by_cases hx : x = u
  · subst x
    have hy : y ≠ v := by rintro rfl; contradiction
    rw [(peaks G c s h u u).1 rfl, (peaks G c s h v u).2.1 hc,
      (peaks G c s h u y).2.1 (Ne.symm (h.proper _ _ hxy))]
    linarith only [((peaks G c s h v y).2.2 hy).2]
  by_cases hy : y = v
  · subst y
    rw [(peaks G c s h v v).1 rfl, (peaks G c s h u v).2.1 (Ne.symm hc),
      (peaks G c s h v x).2.1 (h.proper _ _ hxy)]
    linarith only [((peaks G c s h u x).2.2 hx).2]
  linarith only [((peaks G c s h u x).2.2 hx).2, ((peaks G c s h v y).2.2 hy).2,
    peakLower h u y, peakLower h v x]

private theorem bound (h : Code G c s) {x y : V} (hx : x ≠ y)
    (a : (C × J) ⊕ (V × V)) :
    test G c s (feature c s x) a - test G c s (feature c s y) a ≤ gap G x y := by
  rw [gap, ite_eq_right hx]
  rcases a with ⟨k, j⟩ | ⟨u, v⟩
  · simp only [test, feature, Option.elim_some]
    by_cases he : G x y
    · rw [ite_eq_left he]
      have hn := h.proper _ _ he
      by_cases h1 : c x = k
      · have h2 : c y ≠ k := by rw [← h1]; exact hn.symm
        rcases h.sign x j with ht | ht <;> norm_num [h1, h2, ht]
      rw [ite_eq_right h1]
      rcases h.sign y j with ht | ht <;> split <;> norm_num [ht]
    rw [ite_eq_right he]
    rcases h.sign x j with h1 | h1 <;> rcases h.sign y j with h2 | h2 <;>
      split <;> split <;> norm_num [h1, h2]
  simp only [test]
  by_cases huv : c u = c v ∨ G u v
  · rw [ite_eq_left huv, ite_eq_left huv]
    split <;> norm_num
  obtain ⟨hc, hg⟩ := not_or.mp huv
  rw [ite_eq_right (mt id huv), ite_eq_right (mt id huv)]
  split
  · exact edgeBound h (by assumption) hc hg
  linarith only [rangeBound h u v x hc, rangeBound h v u y (Ne.symm hc)]

private theorem sharp (h : Code G c s) {x y : V} (hx : x ≠ y) :
    ∃ a, |test G c s (feature c s x) a - test G c s (feature c s y) a| = gap G x y := by
  rw [gap, ite_eq_right hx]
  by_cases he : G x y
  · obtain ⟨j⟩ := ‹Nonempty J›
    refine ⟨.inl (c x, j), ?_⟩
    have hn := (h.proper _ _ he).symm
    rcases h.sign x j with ht | ht <;> norm_num [test, feature, he, ht, hn]
  rw [ite_eq_right he]
  by_cases hc : c x = c y
  · obtain ⟨j, hj⟩ := h.distinct hx hc
    refine ⟨.inl (c y, j), ?_⟩
    rcases h.sign x j with h1 | h1 <;> rcases h.sign y j with h2 | h2 <;>
      first | exact (hj (h1.trans h2.symm)).elim | norm_num [test, feature, hc, h1, h2]
  refine ⟨.inr (x, y), ?_⟩
  norm_num [test, hc, he, (peaks G c s h x x).1 rfl, (peaks G c s h y y).1 rfl,
    (peaks G c s h x y).2.1 (Ne.symm hc), (peaks G c s h y x).2.1 hc]

/-- The tests recover the metric in the supremum norm. See `thm:distances`. -/
theorem distances {V C J : Type} [Fintype V] [Fintype C] [Fintype J] [Nonempty J]
    (G : V → V → Prop) (c : V → C) (s : V → J → ℝ) (h : Code G c s) (x y : V) :
    ‖test G c s (feature c s x) - test G c s (feature c s y)‖ = gap G x y := by
  by_cases hx : x = y
  · simp [gap, hx]
  have hn : 0 ≤ gap G x y := by unfold gap; split_ifs <;> norm_num
  have hsym : gap G y x = gap G x y := by
    have ht : G y x ↔ G x y := ⟨h.symm _ _, h.symm _ _⟩
    simp [gap, hx, (Ne.symm hx), ht]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg hn).2
    intro a
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have hb := bound h (Ne.symm hx) a
    rw [hsym] at hb
    exact ⟨by linarith only [hb], bound h hx a⟩
  obtain ⟨a, ha⟩ := sharp h hx
  rw [← ha]
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    norm_le_pi_norm (test G c s (feature c s x) - test G c s (feature c s y)) a

end RandomMetric
