module

public import DirectedKernels.Metric

public section

namespace DirectedKernels

variable {V E : Type*} {K : Heart V E} {u v : V} {l : List E}

/-- Remove a prefix of a simple route and keep the endpoint. -/
lemma suffix (w : E → ℕ) (h : Route K u l v) (hs : (u :: l.map K.head).Nodup)
    (x : V) (hx : x ∈ u :: l.map K.head) :
    ∃ m, Route K x m v ∧ (x :: m.map K.head).Nodup ∧ cost w m ≤ cost w l := by
  induction h with
  | stop =>
    simp only [List.map_nil, List.mem_singleton] at hx
    subst x
    exact ⟨[], .stop _, by simp, le_rfl⟩
  | @more e es v tail ih =>
    rcases List.mem_cons.mp hx with rfl|hx'
    · exact ⟨_, .more _ tail, hs, le_rfl⟩
    obtain ⟨m, hm, hsm, hle⟩ := ih (List.nodup_cons.mp hs).2 hx'
    exact ⟨m, hm, hsm, by rw [cost_cons]; omega⟩

theorem simplify (w : E → ℕ) (h : Route K u l v) :
    ∃ m, Route K u m v ∧ (u :: m.map K.head).Nodup ∧ cost w m ≤ cost w l := by
  induction h with
  | stop => exact ⟨[], .stop _, by simp, le_rfl⟩
  | @more e es v tail ih =>
    obtain ⟨m, hm, hsm, hle⟩ := ih
    by_cases hx : K.tail e ∈ K.head e :: m.map K.head
    · obtain ⟨l', hr, hs, hd⟩ := suffix w hm hsm _ hx
      exact ⟨l', hr, hs, by rw [cost_cons]; omega⟩
    · exact ⟨e :: m, .more e hm, List.nodup_cons.mpr ⟨hx, hsm⟩,
        by rw [cost_cons, cost_cons]; omega⟩

lemma end_mem (h : Route K u l v) : v ∈ u :: l.map K.head := by
  induction h with
  | stop => simp
  | more e _ ih => exact List.mem_cons_of_mem _ ih

lemma end_not_tail (h : Route K u l v) (hs : (u :: l.map K.head).Nodup) :
    v ∉ l.map K.tail := by
  induction h with
  | stop => simp
  | more e tail ih =>
    obtain ⟨hh, ht⟩ := List.nodup_cons.mp hs
    intro he
    rcases List.mem_cons.mp he with hv|hm
    · exact hh (hv ▸ end_mem tail)
    · exact ih ht hm

variable [DecidableEq E] {F : Finset E} {b : ℕ}

lemma disjoint (h : Route K u l v) (hs : (u :: l.map K.head).Nodup)
    (hf : Forced K u v F) : Disjoint l.toFinset F := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hF
  have hl := List.mem_toFinset.mp he
  rcases hf e hF with h₁|h₂
  · exact (List.nodup_cons.mp hs).1 (List.mem_map.mpr ⟨e, hl, h₁⟩)
  · exact end_not_tail h hs (List.mem_map.mpr ⟨e, hl, h₂⟩)

variable [Fintype V] [Fintype E] {r : ℕ}

theorem omitted (hsize : Fintype.card E = Fintype.card V + r)
    (h : Route K u l v) (hs : (u :: l.map K.head).Nodup)
    (hf : Forced K u v F) (hb : 2 * F.card ≤ b + 2) :
    let C := (l.toFinset ∪ F)ᶜ
    2 * r ≤ 2 * C.card + b ∧
    ∀ w : E → ℕ, cost w l + (∑ e ∈ F, w e) + (∑ e ∈ C, w e) = total w := by
  have hd := disjoint h hs hf
  have hn := List.Nodup.of_map K.head (List.nodup_cons.mp hs).2
  have hc := hs.length_le_card
  simp only [List.length_cons, List.length_map] at hc
  constructor
  · rw [Finset.card_compl, Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup hn]
    omega
  · intro w
    have ha := Finset.sum_add_sum_compl (l.toFinset ∪ F) w
    rw [Finset.sum_union hd, List.sum_toFinset w hn] at ha
    exact ha

end DirectedKernels
