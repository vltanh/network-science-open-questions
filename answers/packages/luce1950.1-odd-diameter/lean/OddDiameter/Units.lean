module

public import OddDiameter.Cone

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Search

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x n}

noncomputable def count (T : Search G x n) (v : V) := (T.cone v).card

/-- The number of arcs leaving vertices in the subtree that were not chosen by the search. -/
noncomputable def units (T : Search G x n) (v : V) := (∑ z ∈ T.cone v, load G z) + 1

lemma count_recur (T : Search G x n) (v : V) :
    T.count v = 1 + ∑ z ∈ T.children v, T.count z := by
  unfold count
  simp_rw [card_eq_sum_ones]
  exact T.cone_sum v (fun _ => 1)

lemma count_pos (T : Search G x n) (v : V) : 0 < T.count v :=
  card_pos.mpr ⟨v, T.cone_self v⟩

lemma count_lt (hy : y ∈ T.children v) : T.count y < T.count v := by
  have hh := T.count_recur v
  have ht := single_le_sum (f := T.count) (fun _ _ => Nat.zero_le _) hy
  omega

lemma units_recur (h : Budget G n) (T : Search G x n) (v : V) :
    T.units v = T.unused v + ∑ z ∈ T.children v, T.units z := by
  unfold units
  rw [cone_sum, sum_add_distrib, ← card_eq_sum_ones]
  have hd := T.slots v
  have he := h.load_add v
  omega

lemma units_pos (T : Search G x n) (v : V) : 0 < T.units v := by unfold units; omega

lemma units_degree (T : Search G x n) (v : V) : (G v).card ≤ T.units v := by
  have := single_le_sum (f := load G) (fun _ _ => Nat.zero_le _) (T.cone_self v)
  unfold units
  unfold load at *
  omega

lemma units_le (hz : z ∈ T.cone v) : T.units z ≤ T.units v :=
  Nat.add_le_add_right (sum_le_sum_of_subset (cone_sub hz)) 1

lemma units_two (hz : z ∈ T.cone v) (hb : Branch G z) : 2 ≤ T.units v :=
  le_trans hb (le_trans (T.units_degree z) (units_le hz))

lemma single_exit (h : Budget G n) (hs : G v = {y}) (hy : y ∈ T.children v) :
    T.count v = T.count y + 1 ∧ T.units v = T.units y ∧ T.children v = {y} := by
  have hc : T.children v = {y} := Subset.antisymm (hs ▸ T.subtree _) (singleton_subset_iff.mpr hy)
  have ht := T.slots v
  rw [hs, hc, card_singleton] at ht
  rw [T.count_recur v, units_recur h T v, hc, sum_singleton, sum_singleton]
  exact ⟨by omega, by omega, rfl⟩

lemma one_chain (h : Budget G n) (hu : T.units v = 1) : ∃ z, Run G v z (T.count v) := by
  induction hv : T.count v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    obtain ⟨y, hy⟩ := h.singleton (x := v) (by
      intro hb
      have := units_two (T.cone_self v) hb
      omega)
    by_cases hc : y ∈ T.children v
    · obtain ⟨ht, he, _⟩ := single_exit h hy hc
      obtain ⟨z, hz⟩ := ih (T.count y) (by omega) (v := y) (by omega) rfl
      rw [← hv, ht]
      exact ⟨z, .step hy hz⟩
    have he : T.children v = ∅ := eq_empty_of_forall_notMem fun a ha => by
      have := T.subtree v ha
      rw [hy, mem_singleton] at this
      exact hc (this ▸ ha)
    rw [T.count_recur v, he, sum_empty] at hv
    rw [← hv]
    exact ⟨y, .step hy (.stop _)⟩

lemma through_run (h : Budget G n) (hr : Run G v b s) (hy : Branch G b)
    (hb : b ∈ T.cone v) :
    T.count v = T.count b + s ∧ T.units v = T.units b ∧
    ∀ z ∈ T.cone v, T.level b ≤ T.level z → z ∈ T.cone b := by
  induction hr with
  | stop => exact ⟨rfl, rfl, fun _ hz _ => hz⟩
  | @step v y b i he _ ih =>
    have hn : b ≠ v := by
      intro e
      rw [e] at hy
      simp [Branch, he] at hy
    obtain ⟨u, hu, hbu⟩ := cone_split hb hn
    have he' := T.subtree v hu
    rw [he, mem_singleton] at he'
    subst u
    obtain ⟨hc, he'', hd⟩ := single_exit h he hu
    obtain ⟨hm, hj, ho⟩ := ih hy hbu
    refine ⟨by omega, by omega, ?_⟩
    intro z hz hl
    have hn' : z ≠ v := by
      intro e
      subst z
      exact hn (cone_unique (T.cone_self b) hb (le_antisymm hl (cone_le hb)))
    obtain ⟨a, ha, hza⟩ := cone_split hz hn'
    rw [hd, mem_singleton] at ha
    subst a
    exact ho z hza hl

lemma initial (h : Budget G n) (hr : Run G x b s) (hy : Branch G b)
    (T : Search G x n) :
    Fintype.card V = T.count b + s ∧ excess G + 1 = T.units b ∧
    ∀ z, s ≤ T.level z → z ∈ T.cone b := by
  have hx : b ∈ T.cone x := by rw [T.cone_univ]; exact mem_univ _
  obtain ⟨hc, hu, ht⟩ := through_run h hr hy hx
  refine ⟨?_, ?_, ?_⟩
  · simpa [count, T.cone_univ] using hc
  · simpa [units, T.cone_univ, excess] using hu
  intro z hz
  exact ht z (by simp [T.cone_univ]) ((T.terminal_depth hr hy).le.trans hz)

end OddDiameter.Search
