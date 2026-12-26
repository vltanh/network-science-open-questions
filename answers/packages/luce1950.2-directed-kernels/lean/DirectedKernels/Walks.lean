module

public import DirectedKernels.Defs

public section

namespace DirectedKernels

open Point

variable {V E : Type*} {K : Heart V E} {w : E → ℕ}
  {x y z : Point V E} {u v : V} {a b : ℕ} {l : List E}

@[simp] lemma cost_nil (w : E → ℕ) : cost w [] = 0 := by simp [cost]

@[simp] lemma cost_cons (w : E → ℕ) (e : E) (l : List E) :
    cost w (e :: l) = w e + cost w l := by simp [cost]

lemma Route.snoc (h : Route K u l v) (e : E) (he : K.tail e = v) :
    Route K u (l ++ [e]) (K.head e) := by
  induction h with
  | stop v =>
    subst v
    exact .more e (.stop _)
  | more f _ ih => exact .more f (ih he)

lemma Walk.trans (h : Walk K w x y a) (g : Walk K w y z b) :
    Walk K w x z (a + b) := by
  induction g with
  | stop => exact h
  | next _ edge ih => exact .next ih edge

lemma track (K : Heart V E) (w : E → ℕ) (e : E) {i j : ℕ} (h : i ≤ j) (k : j ≤ w e) :
    Walk K w (pos K w e i) (pos K w e j) (j - i) := by
  induction j, h using Nat.le_induction with
  | base => simpa using Walk.stop (K := K) (w := w) (pos K w e i)
  | succ j hj ih =>
    rw [show j + 1 - i = j - i + 1 by omega]
    exact .next (ih (by omega)) ⟨e, j, k, rfl, rfl⟩

lemma follow (hw : ∀ e, 0 < w e) (h : Route K u l v) :
    Walk K w (branch u) (branch v) (cost w l) := by
  induction h with
  | stop => simp only [cost_nil]; exact .stop _
  | more e _ ih =>
    have hh := track K w e (Nat.zero_le (w e)) le_rfl
    simp only [pos, ↓reduceIte, (hw e).ne', lt_self_iff_false, Nat.sub_zero] at hh
    rw [cost_cons]
    exact hh.trans ih

lemma leave_link (K : Heart V E) (hx : Valid w x) :
    Walk K w x (branch (depart K x)) (remaining w x) := by
  cases x with
  | branch => exact .stop _
  | inside e i =>
    obtain ⟨hi, hi'⟩ := hx
    simpa [pos, hi.ne', hi', (hi.trans hi').ne', depart, remaining] using
      track K w e hi'.le le_rfl

lemma enter_link (K : Heart V E) (hx : Valid w x) :
    Walk K w (branch (entry K x)) x (offset x) := by
  cases x with
  | branch => exact .stop _
  | inside e i =>
    obtain ⟨hi, hi'⟩ := hx
    simpa [pos, hi.ne', hi', entry, offset] using
      track K w e (Nat.zero_le i) hi'.le

lemma chain_walk (hw : ∀ e, 0 < w e) (hx : Valid w x) (hy : Valid w y)
    (h : Route K (depart K x) l (entry K y)) :
    Walk K w x y (remaining w x + cost w l + offset y) :=
  ((leave_link K hx).trans (follow hw h)).trans (enter_link K hy)

/-- A walk either stays inside one link or first goes to a branch. -/
theorem decompose (h : Walk K w x y a) :
    Direct x y a ∨ ∃ l, Route K (depart K x) l (entry K y) ∧
      a = remaining w x + cost w l + offset y := by
  induction h with
  | stop =>
    cases x with
    | branch v => exact .inr ⟨[], .stop v, by simp [remaining, offset]⟩
    | inside e i => exact .inl ⟨e, i, i, rfl, rfl, rfl⟩
  | @next y z t _ arc ih =>
    obtain ⟨e, j, hj, rfl, rfl⟩ := arc
    have he : entry K (pos K w e j) = K.tail e := by
      by_cases h0 : j = 0 <;> simp [pos, h0, hj, entry]
    have ho : offset (pos K w e j) = j := by
      by_cases h0 : j = 0 <;> simp [pos, h0, hj, offset]
    by_cases hl : j + 1 < w e
    · have hn : pos K w e (j + 1) = inside e (j + 1) := by simp [pos, hl]
      rw [hn]
      rcases ih with ⟨f, i, k, rfl, hp, ht⟩ | ⟨l, hr, ht⟩
      · have h0 : j ≠ 0 := by intro h0; simp [h0, pos] at hp
        simp [pos, h0, hj] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact .inl ⟨_, i, _, rfl, rfl, by omega⟩
      · rw [he] at hr
        rw [ho] at ht
        exact .inr ⟨l, hr, by simp [offset, ht, Nat.add_assoc]⟩
    · have hn : pos K w e (j + 1) = branch (K.head e) := by simp [pos, hl]
      rw [hn]
      right
      rcases ih with ⟨f, i, k, rfl, hp, ht⟩ | ⟨l, hr, ht⟩
      · have h0 : j ≠ 0 := by intro h0; simp [h0, pos] at hp
        simp [pos, h0, hj] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨[], .stop _, by simp [remaining, offset]; omega⟩
      · rw [ho] at ht
        exact ⟨l ++ [e], hr.snoc e he.symm, by simp [cost, offset] at *; omega⟩

end DirectedKernels
