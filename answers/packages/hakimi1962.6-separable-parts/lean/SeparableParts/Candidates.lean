module

public import SeparableParts.Branches

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


def high (s : Multiset ℕ) : ℕ := (s.filter (fun z => 3 ≤ z)).card

def ParityTest (s : Multiset ℕ) (b : ℕ) : Prop :=
  Divides 2 s → 2*(s.card+b) ≤ s.sum+2 ∧ 2*(s.card+b) ≠ s.sum

def PairCheck (s : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ x y t, s = x ::ₘ y ::ₘ t → 2 ≤ x → 2 ≤ y → Twos t → Profile x y b

structure Window (s : Multiset ℕ) (b : ℕ) : Prop where
  positive : Positive s
  even : 2 ∣ s.sum
  rank : b+3 ≤ s.card
  size : 2*s.card ≤ s.sum
  leaves : s.count 1+1 ≤ b
  roots : RootBound s b

structure Eligible (s : Multiset ℕ) (b : ℕ) : Prop extends Window s b where
  parity : ParityTest s b
  pairs : PairCheck s b
  two : b=2 → (∀ z ∈ s, z ≤ 3) → 1 ∈ s
  three : b=3 → (∀ z ∈ s, z=1 ∨ z=3) → s.count 1 ≠ 1
  four : b=4 → ¬∀ z ∈ s, z=3

def Interior (s : Multiset ℕ) (b : ℕ) : Prop :=
  s.count 1+2 ≤ b ∧ ∀ z ∈ s, 2*z + 2*s.card ≤ s.sum+2*b

def TwoMarked (s : Multiset ℕ) : Prop :=
  ∃ x y t, s = x ::ₘ y ::ₘ t ∧ 2 ≤ x ∧ 2 ≤ y ∧ Twos t

variable {s t : Multiset ℕ} {x y b : ℕ}

theorem Parts.eligible (h : Parts b 1 s) (hn : b+3 ≤ s.card)
    (hs : 2*s.card ≤ s.sum) : Eligible s b := by
  refine ⟨⟨h.positive,h.even,hn,hs,(h.connected_leaves rfl).2.2 hs,h.hub⟩,?_,?_,?_,?_,?_⟩
  · intro hd
    have := (h.parity hd).2
    have := h.no_even_excess hd
    omega
  · rintro x y t rfl _ _ ht
    exact profile b h ht
  · rintro rfl hm
    exact (h.two hm).1
  · rintro rfl
    exact h.three
  rintro rfl
  exact h.four

theorem high_cons : high (x ::ₘ s) = high s + if 3 ≤ x then 1 else 0 := by
  unfold high
  by_cases h : 3 ≤ x <;> simp [h]

theorem high_eq (h : ∀ z ∈ s, 3 ≤ z) : high s = s.card := by
  unfold high
  rw [filter_eq_self.mpr h]

theorem Twos.low (h : Twos s) : high s = 0 := by
  have ht := eq_replicate_of_mem h
  unfold high
  rw [ht]
  simp [mem_replicate]

theorem high_pos (h : 1 ≤ high s) : ∃ z ∈ s, 3 ≤ z := by
  obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp h)
  exact ⟨z,mem_filter.mp hz⟩

theorem TwoMarked.low (h : TwoMarked s) : high s ≤ 2 := by
  obtain ⟨x,y,t,rfl,_,_,ht⟩ := h
  rw [high_cons,high_cons,ht.low]
  split_ifs <;> omega

theorem TwoMarked.no_leaf (h : TwoMarked s) : 1 ∉ s := by
  obtain ⟨x,y,t,rfl,hx,hy,ht⟩ := h
  intro hm
  simp only [mem_cons] at hm
  rcases hm with hm | hm | hm
  · omega
  · omega
  have := ht _ hm
  omega

theorem two_marked (hn : 2 ≤ s.card) (hl : ∀ z ∈ s, 2 ≤ z)
    (hh : high s ≤ 2) : TwoMarked s := by
  obtain ⟨x,t,rfl,hx⟩ := take_max (s:=s) (by omega)
  rw [card_cons] at hn
  obtain ⟨y,u,rfl,hy⟩ := take_max (s:=t) (by omega)
  refine ⟨x,y,u,rfl,hl _ (by simp),hl _ (by simp),?_⟩
  intro z hz
  have := hl z (by simp [hz])
  have := hy z hz
  have := hx y (mem_cons_self ..)
  obtain ⟨w,rfl⟩ := exists_cons_of_mem hz
  rw [high_cons,high_cons,high_cons] at hh
  split_ifs at hh <;> omega

theorem Eligible.marked (h : Eligible s b) (hs : TwoMarked s) : Parts b 1 s := by
  obtain ⟨x,y,u,rfl,hx,hy,hu⟩ := hs
  have ht := h.pairs _ _ _ rfl hx hy hu
  have hn := h.rank
  rw [card_cons,card_cons] at hn
  rw [eq_replicate_of_mem hu]
  exact profile_parts hx hy ht (by omega)

theorem Window.boundary (h : Window s b) (he : ¬Interior s b) : Parts b 1 s := by
  obtain ⟨m,hm⟩ := h.even
  have hn := h.rank
  have hs := h.size
  have hl := h.leaves
  have hr := h.roots
  obtain ⟨D,d⟩ := degrees_of_bound (by omega) h.positive hm
    (fun z hz => by have := hr z hz;omega)
  have hk : b = leastConnected s m D := by
    unfold leastConnected
    rw [ite_eq_right (by omega)]
    have ht := hr D d.top
    by_contra! hw
    apply he
    refine ⟨by omega,?_⟩
    intro z hz
    have := d.dominates z hz
    omega
  rw [hk]
  exact minimum_connected d (by omega)

theorem Window.leaf (h : Window s b) (hl : 1 ∈ s)
    (he : b=3 → (∀ z ∈ s, z=1 ∨ z=3) → s.count 1 ≠ 1) :
    Eligible s b := by
  refine ⟨h,?_,?_,fun _ _ => hl,he,?_⟩
  · intro hd
    have := hd _ hl
    omega
  · intro x y t hs hx hy ht
    exact (TwoMarked.no_leaf ⟨x,y,t,hs,hx,hy,ht⟩ hl).elim
  intro _ hc
  have := hc _ hl
  omega

theorem Window.large (h : Window s b) (hh : 3 ≤ high s)
    (hm : ∃ z ∈ s, 4 ≤ z) (hp : ParityTest s b) : Eligible s b := by
  obtain ⟨z,hz,h4⟩ := hm
  refine ⟨h,hp,?_,?_,?_,?_⟩
  · intro x y t hs hx hy ht
    have := TwoMarked.low ⟨x,y,t,hs,hx,hy,ht⟩
    omega
  · intro _ hc
    have := hc _ hz
    omega
  · intro _ hc
    have := hc _ hz
    omega
  intro _ hc
  have := hc _ hz
  omega

theorem Window.twos_threes (h : Window s b) (hh : 3 ≤ high s)
    (h2 : 2 ∈ s) (h3 : 3 ∈ s) (hb : b ≠ 2) : Eligible s b := by
  refine ⟨h,?_,?_,fun h => (hb h).elim,?_,?_⟩
  · intro hd
    have := hd _ h3
    omega
  · intro x y t hs hx hy ht
    have := TwoMarked.low ⟨x,y,t,hs,hx,hy,ht⟩
    omega
  · intro _ hc
    have := hc _ h2
    omega
  intro _ hc
  have := hc _ h2
  omega

theorem Eligible.constant (h : Eligible s b) (hb : 2 ≤ b)
    (hq : 3 ≤ x) (he : ∀ z ∈ s, z=x) : Parts b 1 s := by
  have ht := h.even
  have hh := congrArg sum (eq_replicate_of_mem he)
  simp at hh
  rw [hh] at ht
  rw [eq_replicate_of_mem he]
  apply constant_connected hq ht hb h.rank
  intro hx
  subst x
  refine ⟨?_,fun hh => h.four hh he⟩
  intro hb
  have hl := h.two hb (fun z hz => (he z hz).le)
  have := he _ hl
  omega

end SeparableParts
