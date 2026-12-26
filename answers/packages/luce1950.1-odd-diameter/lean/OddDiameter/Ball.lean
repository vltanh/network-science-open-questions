module

public import OddDiameter.Five

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} {G : V → Finset V} {H : Finset V} {x y z : V} {n k T t : ℕ}

/-- Vertices attainable in at most t steps, allowing zero. -/
noncomputable def ball (G : V → Finset V) (H : Finset V) : ℕ → Finset V
  | 0 => H
  | t+1 => H ∪ (ball G H t).biUnion G

noncomputable def shell (G : V → Finset V) (H : Finset V) (t : ℕ) :=
  ball G H (t+1) \ ball G H t

def moore (T n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun _ s => 1 + T*s) n

lemma moore_succ (T s : ℕ) : moore T (s+1) = 1 + T * moore T s := rfl

lemma mem_ball : y ∈ ball G H n ↔ ∃ x ∈ H, ∃ s ≤ n, Walk G x y s := by
  induction n generalizing y with
  | zero =>
    rw [ball]
    refine ⟨fun h => ⟨y, h, 0, le_rfl, .stop _⟩, ?_⟩
    rintro ⟨x, hx, s, hs, hw⟩
    rw [show s = 0 by omega] at hw
    rwa [← hw.zero]
  | succ n ih =>
    rw [ball, mem_union]
    constructor
    · rintro (h|h)
      · exact ⟨y, h, 0, Nat.zero_le _, .stop _⟩
      obtain ⟨u, hu, he⟩ := mem_biUnion.mp h
      obtain ⟨x, hx, s, hs, hw⟩ := ih.mp hu
      exact ⟨x, hx, s+1, by omega, hw.snoc he⟩
    · rintro ⟨x, hx, s, hs, hw⟩
      cases s with
      | zero => exact .inl (hw.zero ▸ hx)
      | succ s =>
        obtain ⟨u, hu, hp⟩ := hw.last
        exact .inr (mem_biUnion.mpr ⟨u, ih.mpr ⟨x, hx, s, by omega, hp⟩, hu⟩)

lemma ball_mono (G : V → Finset V) (H : Finset V) (t : ℕ) :
    ball G H t ⊆ ball G H (t+1) := by
  intro v hv
  obtain ⟨u, hu, s, hs, hw⟩ := mem_ball.mp hv
  exact mem_ball.mpr ⟨u, hu, s, by omega, hw⟩

lemma bounded_ball (hd : ∀ v, (G v).card ≤ T) (x : V) (n : ℕ) :
    (ball G {x} n).card ≤ moore T n := by
  induction n with
  | zero => simp [ball, moore]
  | succ n ih =>
    have hs : (∑ v ∈ ball G {x} n, (G v).card) ≤ (ball G {x} n).card * T := by
      rw [← sum_const_nat (s := ball G {x} n) (m := T) (f := fun _ => T) (fun _ _ => rfl)]
      exact sum_le_sum fun _ _ => hd _
    rw [ball, moore_succ, Nat.mul_comm T]
    apply le_trans (card_union_le _ _)
    rw [card_singleton]
    exact Nat.add_le_add le_rfl (card_biUnion_le.trans (hs.trans (Nat.mul_le_mul_right T ih)))

lemma shell_next (G : V → Finset V) (H : Finset V) (t : ℕ) :
    shell G H (t+1) ⊆ (shell G H t).biUnion G := by
  intro v hv
  obtain ⟨he, hn⟩ := mem_sdiff.mp hv
  rw [ball] at he
  rcases mem_union.mp he with hm|hm
  · exact False.elim (hn (by rw [ball]; exact mem_union.mpr (.inl hm)))
  obtain ⟨u, hu, hw⟩ := mem_biUnion.mp hm
  refine mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨hu, ?_⟩, hw⟩
  intro hx
  exact hn (by rw [ball]; exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨u, hx, hw⟩)))

lemma shell_card (G : V → Finset V) (H : Finset V) (t : ℕ) :
    (shell G H t).card + (ball G H t).card = (ball G H (t+1)).card :=
  card_sdiff_add_card_eq_card (ball_mono G H t)

lemma shell_load (G : V → Finset V) (H : Finset V) (t : ℕ) :
    (∑ v ∈ shell G H t, load G v) + (∑ v ∈ ball G H t, load G v) =
      ∑ v ∈ ball G H (t+1), load G v :=
  sum_sdiff (ball_mono G H t)

lemma step_load (h : Within G n) (H : Finset V) :
    (H.biUnion G).card ≤ H.card + ∑ v ∈ H, load G v := by
  apply card_biUnion_le.trans
  rw [Nat.add_comm, card_eq_sum_ones, ← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun v _ => (h.load_add v).symm)

lemma shell_width (h : Within G n) (H : Finset V) (t : ℕ) :
    (shell G H t).card ≤ H.card + ∑ v ∈ ball G H t, load G v := by
  induction t with
  | zero =>
    rw [ball]
    apply le_trans _ (step_load h H)
    apply card_le_card
    intro v hv
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hv
    rw [ball, ball] at hm
    exact (mem_union.mp hm).resolve_left hn
  | succ t ih =>
    have hh := (card_le_card (shell_next G H t)).trans (step_load h _)
    have := shell_load G H t
    omega

variable [Fintype V]

lemma width_bound (h : Within G n) (H : Finset V) (t : ℕ) :
    (shell G H t).card ≤ H.card + excess G :=
  (shell_width h H t).trans (Nat.add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)))

lemma growth (h : Within G n) (H : Finset V) (t : ℕ) :
    (ball G H (t+1)).card ≤ H.card + (shell G H 0).card + t*(H.card + excess G) := by
  induction t with
  | zero =>
    have hh := shell_card G H 0
    rw [ball] at hh
    omega
  | succ t ih =>
    have := shell_card G H (t+1)
    have := width_bound h H (t+1)
    rw [Nat.succ_mul]
    omega

end OddDiameter
