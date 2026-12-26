module

public import DirectedKernels.Routes

public section

namespace DirectedKernels

variable {V E : Type*} [DecidableEq E] {K : Heart V E} {u v : V}
  {w w' : E → ℕ} {F : Finset E} {d N d' N' r b s : ℕ}

lemma Tests.transfer (h : Tests K w d N) (hi : ∀ e, 2 ≤ w' e → 2 ≤ w e)
    (hp : ∀ x y A c, Forced K x y A → 2 * A.card ≤ c + 2 → c ≤ 2 →
      Pass K w d N x y A c → Pass K w' d' N' x y A c) :
    Tests K w' d' N' := by
  obtain ⟨base, cycle, same, first, last, cross⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact hp _ _ _ _ (by simp [Forced]) (by simp) (by decide) (base x y)
  · intro x
    obtain ⟨e, he, h⟩ := cycle x
    exact ⟨e, he, hp _ _ _ _ (by simp [Forced]) (by simp) (by decide) h⟩
  · intro e he
    exact hp _ _ _ _ (by simp [Forced]) (by simp) (by decide) (same e (hi _ he))
  · intro e y he
    exact hp _ _ _ _ (by simp [Forced]) (by simp) (by decide) (first e y (hi _ he))
  · intro x f hf
    exact hp _ _ _ _ (by simp [Forced]) (by simp) (by decide) (last x f (hi _ hf))
  · intro e f he hf hne
    exact hp _ _ _ _ (by simp [Forced]) (by simp [hne]) (by decide)
      (cross e f (hi _ he) (hi _ hf) hne)

lemma Tests.from_strong (h : Strong K)
    (hp : ∀ x y A c, Forced K x y A → 2 * A.card ≤ c + 2 → c ≤ 2 →
      Pass K w d N x y A c) : Tests K w d N := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact hp _ _ _ _ (by simp [Forced]) (by simp) (by decide)
  · intro x
    obtain ⟨e, he⟩ := h.2 x
    exact ⟨e, he, hp _ _ _ _ (by simp [Forced]) (by simp) (by decide)⟩
  · intro e _
    exact hp _ _ _ _ (by simp [Forced]) (by simp) (by decide)
  · intro e y _
    exact hp _ _ _ _ (by simp [Forced]) (by simp) (by decide)
  · intro x f _
    exact hp _ _ _ _ (by simp [Forced]) (by simp) (by decide)
  · intro e f _ _ hne
    exact hp _ _ _ _ (by simp [Forced]) (by simp [hne]) (by decide)

theorem capped_sum (hw : ∀ e, 0 < w e) (C : Finset E) (hc : 2 * r ≤ 2 * C.card + b)
    (hs : r + s ≤ (∑ e ∈ C, w e) + b) : r + s ≤ (∑ e ∈ C, cap s w e) + b := by
  by_cases he : ∀ e ∈ C, w e ≤ s + 1
  · have hh : (∑ e ∈ C, cap s w e) = ∑ e ∈ C, w e :=
      Finset.sum_congr rfl fun e hm => min_eq_left (he e hm)
    rwa [hh]
  push Not at he
  obtain ⟨e, hm, he⟩ := he
  have h1 : (C.erase e).card ≤ ∑ f ∈ C.erase e, cap s w f := by
    simpa using (C.erase e).card_nsmul_le_sum (cap s w) 1
      (fun f _ => le_min (hw f) (by omega))
  have h2 := C.sum_erase_add (cap s w) hm
  have h3 : cap s w e = s + 1 := min_eq_right he.le
  rw [Finset.card_erase_of_mem hm] at h1
  omega

variable [Fintype V] [Fintype E]

lemma pass_transfer (hsize : Fintype.card E = Fintype.card V + r)
    (hf : Forced K u v F) (hb : 2 * F.card ≤ b + 2)
    (ht : ∀ C : Finset E, 2 * r ≤ 2 * C.card + b →
      r + s ≤ (∑ e ∈ C, w e) + b → r + s ≤ (∑ e ∈ C, w' e) + b)
    (h : Pass K w (r + s) (total w) u v F b) :
    Pass K w' (r + s) (total w') u v F b := by
  obtain ⟨l, hr, hl⟩ := h
  obtain ⟨m, hm, hs, he⟩ := simplify w hr
  obtain ⟨hc, ha⟩ := omitted hsize hm hs hf hb
  have hw := ha w
  have hw' := ha w'
  have ht' := ht _ hc (by omega)
  exact ⟨m, hm, by omega⟩

lemma threshold_transfer (hsize : Fintype.card E = Fintype.card V + r)
    (hw' : ∀ e, 0 < w' e) (hi : ∀ e, 2 ≤ w' e → 2 ≤ w e)
    (ht : ∀ (C : Finset E) (b : ℕ), 2 * r ≤ 2 * C.card + b →
      r + s ≤ (∑ e ∈ C, w e) + b → r + s ≤ (∑ e ∈ C, w' e) + b)
    (h : Threshold K w r s) : Threshold K w' r s := by
  apply sufficient hw'
  apply (necessary h).transfer hi
  intro x y A c hf hb _
  exact pass_transfer hsize hf hb (fun C => ht C c)

theorem monotone (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hle : ∀ e, w e ≤ w' e) (hi : ∀ e, w e = 1 → w' e = 1)
    (h : Threshold K w r s) : Threshold K w' r s := by
  refine threshold_transfer hsize (fun e => (hw e).trans_le (hle e)) ?_ ?_ h
  · intro e he
    specialize hw e
    specialize hi e
    omega
  · intro C b _ hc
    exact hc.trans (Nat.add_le_add_right (Finset.sum_le_sum fun e _ => hle e) b)

/-- The cutoff depends on the desired saving s in diameter, irrespective of the excess. -/
theorem truncation (hs : 1 ≤ s) (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) : Threshold K w r s ↔ Threshold K (cap s w) r s := by
  have hp : ∀ e, 0 < cap s w e := fun e => lt_min (hw e) (by omega)
  constructor
  · apply threshold_transfer hsize hp (fun e h => h.trans (min_le_left _ _))
    exact fun C _ => capped_sum hw C
  · apply monotone hsize hp (fun e => min_le_left _ _)
    intro e he
    unfold cap at he
    omega

end DirectedKernels
