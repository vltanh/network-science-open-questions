module

public import OddDiameter.Defs

public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} {G : V → Finset V} {x y z : V} {n k t : ℕ}

lemma Walk.zero (w : Walk G x y 0) : x = y := by cases w; rfl

lemma Walk.first (w : Walk G x y (t+1)) : ∃ u ∈ G x, Walk G u y t := by
  cases w with
  | step e p => exact ⟨_, e, p⟩

lemma Walk.snoc (w : Walk G x y t) (e : z ∈ G y) : Walk G x z (t+1) := by
  induction w with
  | stop => exact .step e (.stop _)
  | step f _ ih => exact .step f (ih e)

lemma Walk.last (w : Walk G x y (t+1)) : ∃ u, y ∈ G u ∧ Walk G x u t := by
  induction t generalizing x with
  | zero =>
    obtain ⟨u, hu, hw⟩ := w.first
    exact ⟨x, hw.zero ▸ hu, .stop _⟩
  | succ t ih =>
    obtain ⟨u, hu, hw⟩ := w.first
    obtain ⟨v, hv, hs⟩ := ih hw
    exact ⟨v, hv, .step hu hs⟩

lemma Within.positive (h : Within G n) (x : V) : 1 ≤ (G x).card := by
  obtain ⟨t, ht, _, w⟩ := h x x
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨u, hu, _⟩ := w.first
    exact card_pos.mpr ⟨u, hu⟩

lemma Within.singleton (h : Within G n) (hx : ¬ Branch G x) : ∃ y, G x = {y} := by
  have := h.positive x
  unfold Branch at hx
  exact card_eq_one.mp (by omega)

lemma Within.load_add (h : Within G n) (v : V) : load G v + 1 = (G v).card :=
  Nat.sub_add_cancel (h.positive v)

lemma Run.walk (h : Run G x y k) : Walk G x y k := by
  induction h with
  | stop => exact .stop _
  | step e _ ih => exact .step (by rw [e]; exact mem_singleton_self _) ih

lemma Run.before (h : Run G x y k) (w : Walk G x z t) (ht : t < k) :
    (G z).card = 1 := by
  induction h generalizing t with
  | stop => omega
  | step e _ ih =>
    cases t with
    | zero => rw [← w.zero, e, card_singleton]
    | succ t =>
      obtain ⟨u, hu, hw⟩ := w.first
      rw [e, mem_singleton] at hu
      subst u
      exact ih hw (by omega)

lemma Run.remainder (h : Run G x y k) (w : Walk G x z t) (ht : k ≤ t) :
    Walk G y z (t-k) := by
  induction h generalizing t with
  | stop => exact w
  | step e _ ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨u, hu, hw⟩ := w.first
      rw [e, mem_singleton] at hu
      subst u
      rw [Nat.add_sub_add_right]
      exact ih hw (by omega)

lemma Run.snoc (h : Run G x y k) (e : G y = {z}) : Run G x z (k+1) := by
  induction h with
  | stop => exact .step e (.stop _)
  | step e' _ ih => exact .step e' (ih e)

lemma Run.ends (h : Within G n) (hr : Run G x y k) (hs : ¬ HasRun G (k+1)) :
    Branch G y := by
  by_contra he
  obtain ⟨u, hu⟩ := h.singleton he
  exact hs ⟨x, u, hr.snoc hu⟩

variable [Fintype V]

lemma mem_rev : y ∈ rev G x ↔ x ∈ G y := by simp [rev]

lemma rev_rev (G : V → Finset V) : rev (rev G) = G := by
  funext x
  ext y
  rw [mem_rev, mem_rev]

lemma Walk.reverse (w : Walk G x y t) : Walk (rev G) y x t := by
  induction w with
  | stop => exact .stop _
  | step e _ ih => exact ih.snoc (mem_rev.mpr e)

lemma Within.reverse (h : Within G n) : Within (rev G) n := by
  intro x y
  obtain ⟨t, ht, hs, w⟩ := h y x
  exact ⟨t, ht, hs, w.reverse⟩

lemma rev_size (G : V → Finset V) : size (rev G) = size G := by
  unfold size rev
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter]
  congr 1
  ext
  simp

theorem excess_size (h : Within G n) : excess G + Fintype.card V = size G := by
  unfold excess size
  rw [← card_univ, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => h.load_add _

lemma rev_excess (h : Within G n) : excess (rev G) = excess G := by
  have hh := excess_size h.reverse
  rw [rev_size] at hh
  have := excess_size h
  omega

lemma Budget.close (h : Budget G n) : Ordinary G n := by
  rcases h with h|h
  · intro x y
    obtain ⟨t, _, ht, hw⟩ := h x y
    exact ⟨t, ht, hw⟩
  · exact h.2

lemma Budget.enlarge (h : Budget G n) : Within G (n+1) := by
  rcases h with h|⟨hm, h⟩
  · intro x y
    obtain ⟨t, hs, ht, hw⟩ := h x y
    exact ⟨t, hs, by omega, hw⟩
  · intro x y
    obtain ⟨u, hu, v, hv, he⟩ := one_lt_card.mp (show 1 < (univ : Finset V).card by
      rw [card_univ]
      omega)
    obtain ⟨w, hw⟩ : ∃ w, x ≠ w := by
      by_cases hx : x = u
      · exact ⟨v, by rw [hx]; exact he⟩
      · exact ⟨u, hx⟩
    obtain ⟨s, _, hs⟩ := h x w
    cases s with
    | zero => exact False.elim (hw hs.zero)
    | succ s =>
      obtain ⟨a, ha, _⟩ := hs.first
      obtain ⟨t, ht, hp⟩ := h a y
      exact ⟨t+1, by omega, by omega, .step ha hp⟩

lemma Budget.reverse (h : Budget G n) : Budget (rev G) n := by
  rcases h with h|⟨hm, h⟩
  · exact .inl h.reverse
  · refine .inr ⟨hm, ?_⟩
    intro x y
    obtain ⟨t, ht, hw⟩ := h y x
    exact ⟨t, ht, hw.reverse⟩

lemma Budget.positive (h : Budget G n) (x : V) : 1 ≤ (G x).card := h.enlarge.positive x

lemma Budget.singleton (h : Budget G n) (hx : ¬ Branch G x) : ∃ y, G x = {y} :=
  h.enlarge.singleton hx

lemma Budget.load_add (h : Budget G n) (x : V) : load G x + 1 = (G x).card :=
  h.enlarge.load_add x

end OddDiameter
