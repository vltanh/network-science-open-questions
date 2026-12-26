module

public import OddDiameter.Groups

public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} {G : V → Finset V} {x v y b z : V} {k t : ℕ}

lemma Walk.append (w : Walk G x y k) (w' : Walk G y z t) : Walk G x z (k+t) := by
  induction w with
  | stop => simpa using w'
  | step e _ ih =>
    rw [Nat.succ_add]
    exact .step e (ih w')

namespace Search

variable [Fintype V] {T : Search G x (2*k+1)}

lemma run_after (h : Budget G (2*k+1)) (hc : T.cost y = 0) (he : T.owner v = y)
    (hl : k+1 < T.level v) (ht : T.level v + t ≤ 2*k+2) :
    ∃ w, Run G v w t := by
  induction t generalizing v with
  | zero => exact ⟨_, .stop _⟩
  | succ t ih =>
    obtain ⟨u, hu⟩ := h.singleton (linear hc he hl)
    cases t with
    | zero => exact ⟨_, .step hu (.stop _)⟩
    | succ s =>
      have hmu : u ∈ G v := by simp [hu]
      obtain ⟨hu', he'⟩ := advance hc he hl.le (by omega) hmu
      obtain ⟨w, hw⟩ := ih he' (by omega) (by omega)
      exact ⟨w, .step hu hw⟩

lemma child_owner (hb : T.level b = k) (hy : y ∈ T.free b) :
    T.level y = k+1 ∧ T.owner y = y := by
  have ht := next_level (mem_free.mp hy).1
  exact ⟨by omega, owner_self (by omega)⟩

lemma free_full (h : Budget G (2*k+1)) (hs : ¬ HasRun G (k+1))
    (hk : 2 ≤ k) (hb : T.level b = k) (hy : y ∈ T.free b) :
    Full G k y := by
  obtain ⟨hl, he⟩ := child_owner hb hy
  have hc := (mem_free.mp hy).2
  have hall : ∀ v ∈ G y, ∃ w, Run G v w k := by
    intro v hv
    obtain ⟨hlv, hev⟩ := advance hc he hl.ge (by omega) hv
    exact run_after h hc hev (by omega) (by omega)
  refine ⟨?_, hall⟩
  by_contra hh
  obtain ⟨v, hv⟩ := h.singleton hh
  obtain ⟨w, hw⟩ := hall v (by simp [hv])
  exact hs ⟨y, w, .step hv hw⟩

lemma stay (hb : T.level b = k) (hy : y ∈ T.free b) (w : Walk G y v t) (ht : t ≤ k) :
    T.level v = k+1+t ∧ T.owner v = y := by
  induction t generalizing v with
  | zero =>
    rw [← w.zero]
    exact child_owner hb hy
  | succ t ih =>
    obtain ⟨u, hu, hw⟩ := w.last
    obtain ⟨hl, he⟩ := ih hw (by omega)
    obtain ⟨hl', he'⟩ := advance (mem_free.mp hy).2 he (by omega) (by omega) hu
    exact ⟨by omega, he'⟩

lemma terminal_witness (h : Budget G (2*k+1)) (hb : T.level b = k) (hy : y ∈ T.free b) :
    ∃ u, T.owner u = y ∧ T.level u = 2*k+1 := by
  have reach : ∀ t : ℕ, ∃ u, Walk G y u t := by
    intro t
    induction t with
    | zero => exact ⟨_, .stop _⟩
    | succ t ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := card_pos.mp (h.positive u)
      exact ⟨v, hu.snoc hv⟩
  obtain ⟨u, hu⟩ := reach k
  obtain ⟨hl, he⟩ := stay hb hy hu le_rfl
  exact ⟨u, he, by omega⟩

lemma other_terminal_outside (h : Budget G (2*k+1)) (hr : Run G x b k)
    (hs : ¬ HasRun G (k+1)) (hk : 2 ≤ k) (hy : y ∈ T.free b) {u : V}
    (hu : T.owner u ≠ y) (hl : T.level u = 2*k+1) :
    ∃ v c, Run G v c k ∧ c ≠ b ∧ ∃ a, Full G k a ∧ v ∈ G a := by
  have hb := T.terminal_depth hr (hr.ends h.enlarge hs)
  obtain ⟨s, ht, w⟩ := h.close y u
  have ht' : k < s := by
    by_contra! hh
    exact hu (stay hb hy w hh).2
  cases s with
  | zero => omega
  | succ t =>
    obtain ⟨v, hv, hw⟩ := w.first
    obtain ⟨c, hc⟩ := (free_full h hs hk hb hy).2 v hv
    refine ⟨v, c, hc, ?_, y, free_full h hs hk hb hy, hv⟩
    intro e
    subst c
    have hj := T.best _ _ (hr.walk.append (hc.remainder hw (by omega)))
    omega

lemma other_terminal (h : Budget G (2*k+1)) (hr : Run G x b k)
    (hs : ¬ HasRun G (k+1)) (hk : 2 ≤ k) (hc : 2 ≤ (T.free b).card) :
    ∃ v c, Run G v c k ∧ c ≠ b ∧ ∃ a, Full G k a ∧ v ∈ G a := by
  have hb := T.terminal_depth hr (hr.ends h.enlarge hs)
  obtain ⟨y, hy, z, hz, he⟩ := one_lt_card.mp hc
  obtain ⟨u, hu, hl⟩ := terminal_witness h hb hz
  exact other_terminal_outside h hr hs hk hy (by rw [hu]; exact he.symm) hl

end Search

end OddDiameter
