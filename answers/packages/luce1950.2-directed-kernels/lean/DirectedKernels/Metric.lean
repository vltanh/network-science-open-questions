module

public import DirectedKernels.Walks

public section

namespace DirectedKernels

open Point

variable {V E : Type*} {K : Heart V E} {w : E → ℕ}
  {x y : Point V E} {d N : ℕ}

lemma routed (h : Allows K w d N) (hx : Valid w x) (hy : Valid w y)
    (hn : ∀ t, 0 < t → ¬ Direct x y t) :
    ∃ l, Route K (depart K x) l (entry K y) ∧
      remaining w x + cost w l + offset y + d ≤ N ∧
      0 < remaining w x + cost w l + offset y := by
  obtain ⟨t, ht, ht', hw⟩ := h x y hx hy
  obtain ⟨l, hl, rfl⟩ := (decompose hw).resolve_left (hn _ ht)
  exact ⟨l, hl, ht', ht⟩

variable [DecidableEq E]

theorem necessary (h : Allows K w d N) : Tests K w d N := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    obtain ⟨l, hr, ht, _⟩ := routed (x := branch u) (y := branch v) h trivial trivial
      (by simp [Direct])
    exact ⟨l, hr, by simpa [remaining, offset] using ht⟩
  · intro u
    obtain ⟨l, hr, ht, hp⟩ := routed (x := branch u) (y := branch u) h trivial trivial
      (by simp [Direct])
    simp only [depart, entry, remaining, offset, zero_add, add_zero] at hr ht hp
    cases l with
    | nil => simp at hp
    | cons e es =>
      have hc : K.tail e = u ∧ Route K (K.head e) es u := by
        generalize hu : u = v at hr
        cases hr
        exact ⟨rfl, ‹Route _ _ _ _›⟩
      refine ⟨e, hc.1, es, hc.1.symm ▸ hc.2, ?_⟩
      simp only [cost_cons] at ht
      simp only [Finset.sum_singleton]
      omega
  · intro e he
    obtain ⟨l, hr, ht, _⟩ := routed (x := inside e 1) (y := inside e 1) h
      ⟨by omega, he⟩ ⟨by omega, he⟩ (by simp [Direct]; omega)
    refine ⟨l, hr, ?_⟩
    simp only [remaining, offset] at ht
    simp only [Finset.sum_singleton]
    omega
  · intro e v he
    obtain ⟨l, hr, ht, _⟩ := routed (x := inside e 1) (y := branch v) h
      ⟨by omega, he⟩ trivial (by simp [Direct])
    refine ⟨l, hr, ?_⟩
    simp only [remaining, offset] at ht
    simp only [Finset.sum_singleton]
    omega
  · intro u f hf
    obtain ⟨l, hr, ht, _⟩ := routed (x := branch u) (y := inside f (w f - 1)) h
      trivial ⟨by omega, by omega⟩ (by simp [Direct])
    refine ⟨l, hr, ?_⟩
    simp only [remaining, offset] at ht
    simp only [Finset.sum_singleton]
    omega
  · intro e f he hf hne
    obtain ⟨l, hr, ht, _⟩ := routed (x := inside e 1) (y := inside f (w f - 1)) h
      ⟨by omega, he⟩ ⟨by omega, by omega⟩ (by simp [Direct, hne.symm])
    refine ⟨l, hr, ?_⟩
    simp only [remaining, offset] at ht
    simp [hne]
    omega

omit [DecidableEq E] in
lemma Route.positive {u v : V} {l : List E} (hw : ∀ e, 0 < w e)
    (h : Route K u l v) (hne : u ≠ v) : 0 < cost w l := by
  cases h with
  | stop => exact False.elim (hne rfl)
  | more e _ => rw [cost_cons]; exact Nat.add_pos_left (hw e) _

theorem sufficient (hw : ∀ e, 0 < w e) (h : Tests K w d N) : Allows K w d N := by
  obtain ⟨base, cycle, same, first, last, cross⟩ := h
  intro x y hx hy
  cases x with
  | branch u =>
    cases y with
    | branch v =>
      by_cases hne : u = v
      · subst v
        obtain ⟨e, rfl, l, hr, ht⟩ := cycle u
        refine ⟨_, ?_, ?_, follow hw (.more e hr)⟩
        · rw [cost_cons]; exact Nat.add_pos_left (hw e) _
        · simp only [Finset.sum_singleton] at ht
          rw [cost_cons]; omega
      · obtain ⟨l, hr, ht⟩ := base u v
        exact ⟨_, hr.positive hw hne, by simpa using ht, follow hw hr⟩
    | inside f j =>
      obtain ⟨hj, hj'⟩ := hy
      obtain ⟨l, hr, ht⟩ := last u f (by omega)
      simp only [Finset.sum_singleton] at ht
      refine ⟨_, ?_, ?_, chain_walk hw hx (y := inside f j) ⟨hj, hj'⟩ hr⟩ <;>
        simp only [remaining, offset] <;> omega
  | inside e i =>
    obtain ⟨hi, hi'⟩ := hx
    cases y with
    | branch v =>
      obtain ⟨l, hr, ht⟩ := first e v (by omega)
      simp only [Finset.sum_singleton] at ht
      refine ⟨_, ?_, ?_, chain_walk hw (x := inside e i) ⟨hi, hi'⟩ hy hr⟩ <;>
        simp only [remaining, offset] <;> omega
    | inside f j =>
      obtain ⟨hj, hj'⟩ := hy
      by_cases hne : e = f
      · subst f
        obtain ⟨l, hr, ht⟩ := same e (by omega)
        simp only [Finset.sum_singleton] at ht
        by_cases hij : i < j
        · refine ⟨j - i, by omega, by omega, ?_⟩
          simpa [pos, hi.ne', hi', hj.ne', hj'] using track K w e hij.le hj'.le
        · refine ⟨_, ?_, ?_, chain_walk hw (x := inside e i) (y := inside e j)
            ⟨hi, hi'⟩ ⟨hj, hj'⟩ hr⟩ <;> simp only [remaining, offset] <;> omega
      · obtain ⟨l, hr, ht⟩ := cross e f (by omega) (by omega) hne
        simp [hne] at ht
        refine ⟨_, ?_, ?_, chain_walk hw (x := inside e i) (y := inside f j)
          ⟨hi, hi'⟩ ⟨hj, hj'⟩ hr⟩ <;> simp only [remaining, offset] <;> omega

theorem metric (hw : ∀ e, 0 < w e) :
    Allows K w d N ↔ Tests K w d N :=
  ⟨necessary, sufficient hw⟩

end DirectedKernels
