module

public import SeparableParts.Tree

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


/-- Local degrees for one block under the two-vertex bundle convention. -/
structure Block (s : Multiset ℕ) : Prop where
  order : 2 ≤ s.card
  positive : Positive s
  even : 2 ∣ s.sum
  minimum : 3 ≤ s.card → ∀ z ∈ s, 2 ≤ z
  maximum : ∀ z ∈ s, 2*z + 2*s.card ≤ s.sum + 4

/-- Degree certificates from a block incidence forest. The indices record
the number of blocks and the number of connected components respectively. -/
inductive Parts : ℕ → ℕ → Multiset ℕ → Prop
  | empty : Parts 0 0 0
  | isolated {b c : ℕ} {s t : Multiset ℕ}
      (block : Block s) (rest : Parts b c t) : Parts (b+1) (c+1) (s+t)
  | attach {b c x y : ℕ} {s t : Multiset ℕ}
      (block : Block (x ::ₘ s)) (rest : Parts b c (y ::ₘ t)) :
      Parts (b+1) c ((x+y) ::ₘ (s+t))

def Attains (s : Multiset ℕ) (b : ℕ) : Prop := ∃ c, Parts b c s

variable {s t : Multiset ℕ} {x y a b c : ℕ}

theorem bundle (hx : 0 < x) : Block (x ::ₘ x ::ₘ 0) := by
  constructor <;> simp [Positive,hx] <;> omega

theorem Block.pair (h : Block (x ::ₘ s)) (hn : (x ::ₘ s).card = 2) : s = x ::ₘ 0 := by
  obtain ⟨y,rfl⟩ := card_eq_one.mp (show s.card = 1 by rw [card_cons] at hn; omega)
  have hl := h.maximum
  simp at hl
  rw [show y = x by omega]
  rfl

theorem Block.end (h : Block (x ::ₘ s)) : 0 < x ∧ 0 < s.card := by
  have ht := h.order
  rw [card_cons] at ht
  exact ⟨h.positive x (mem_cons_self ..),by omega⟩

theorem Block.single (h : Block s) : Parts 1 1 s := by
  simpa using Parts.isolated h Parts.empty

theorem Parts.leaf (hx : 0 < x) (h : Parts b c (y ::ₘ s)) :
    Parts (b+1) c (x ::ₘ (x+y) ::ₘ s) := by
  have ht := Parts.attach (bundle hx) h
  rw [cons_add,zero_add] at ht
  rw [cons_swap x]
  exact ht

theorem Block.dense (h : Block s) : 2*s.card ≤ s.sum+2 := by
  rcases h.order.eq_or_lt with hn | hn
  · have hs := card_mul_le (s:=s) (x:=1) (fun z hz => h.positive z hz)
    omega
  have hs := card_mul_le (h.minimum hn)
  omega

theorem Block.dense_even (h : Block s) (hd : Divides 2 s) : 2*s.card ≤ s.sum := by
  have hs := card_mul_le (s:=s) (x:=2) (fun z hz =>
    Nat.le_of_dvd (h.positive z hz) (hd z hz))
  omega

theorem Block.no_leaves (h : Block s) :
    s.count 1 = 0 ∨ s = 1 ::ₘ 1 ::ₘ 0 := by
  by_cases hw : 1 ∈ s
  · obtain ⟨t,rfl⟩ := exists_cons_of_mem hw
    have hn := h.order
    rcases hn.eq_or_lt with h2 | h2
    · right
      rw [h.pair h2.symm]
    have := h.minimum h2 1 (mem_cons_self ..)
    omega
  exact .inl (count_eq_zero.mpr hw)

theorem Parts.positive (h : Parts b c s) : Positive s := by
  induction h with
  | empty => simp
  | isolated bl _ ih => exact positive_add.mpr ⟨bl.positive,ih⟩
  | attach bl _ ih =>
    have hp := bl.positive
    simp only [positive_cons,positive_add] at hp ih ⊢
    exact ⟨by omega,hp.2,ih.2⟩

theorem Parts.even (h : Parts b c s) : 2 ∣ s.sum := by
  induction h with
  | empty => simp
  | isolated bl _ ih => rw [sum_add]; exact Nat.dvd_add bl.even ih
  | attach bl _ ih =>
    have hp := bl.even
    simp only [sum_cons,sum_add] at hp ih ⊢
    omega

theorem Parts.zero (h : Parts b 0 s) : b = 0 ∧ s = 0 := by
  generalize hc : 0 = c at h
  induction h with
  | empty => simp
  | isolated => omega
  | attach _ _ ih =>
    have he := (ih hc).2
    simp at he

theorem Parts.nonempty (h : Parts b c (x ::ₘ s)) : 0 < c := by
  by_contra! hc
  rw [show c = 0 by omega] at h
  have := h.zero.2
  simp at this

theorem Parts.rank (h : Parts b c s) : b+c ≤ s.card := by
  induction h with
  | empty => simp
  | isolated bl _ ih =>
    have := bl.order
    rw [card_add]
    omega
  | attach bl _ ih =>
    have := bl.end.2
    simp only [card_add,card_cons] at ih ⊢
    omega

theorem Parts.size (h : Parts b c s) : 2*b ≤ s.sum ∧ 2*s.card ≤ s.sum + 2*b := by
  induction h with
  | empty => simp
  | isolated bl _ ih =>
    have := bl.order
    have := bl.dense
    rw [sum_add,card_add]
    omega
  | attach bl _ ih =>
    have h1 := bl.order
    have h2 := bl.dense
    simp only [sum_cons,sum_add,card_cons,card_add] at h1 h2 ih ⊢
    omega

theorem Parts.hub (h : Parts b c s) : ∀ z ∈ s, 2*z + 2*s.card ≤ s.sum + 2*b + 2 := by
  induction h with
  | empty => simp
  | isolated bl hr ih =>
    intro z hz
    rw [card_add,sum_add]
    rcases mem_add.mp hz with hl | hl
    · have := bl.maximum z hl
      have := hr.size.2
      omega
    have := ih z hl
    have := bl.dense
    omega
  | @attach b c x y u v bl hr ih =>
    intro z hz
    have ht := bl.maximum
    have h1 := ht x (mem_cons_self ..)
    have h2 := ih y (mem_cons_self ..)
    have h3 := hr.size.2
    have h4 := bl.dense
    simp only [sum_cons,sum_add,card_cons,card_add] at h1 h2 h3 h4 ht ih ⊢
    rcases mem_cons.mp hz with rfl | hz
    · omega
    rcases mem_add.mp hz with hl | hl
    · have := ht z (mem_cons_of_mem hl)
      omega
    have := ih z (mem_cons_of_mem hl)
    omega

theorem Parts.parity (h : Parts b c s) (hd : Divides 2 s) :
    4*b ≤ s.sum ∧ 2*(s.card+b) ≤ s.sum+2*c := by
  induction h with
  | empty => simp
  | isolated bl _ ih =>
    have ha := bl.dense_even (fun z hz => hd z (mem_add.mpr (.inl hz)))
    have := bl.order
    specialize ih (fun z hz => hd z (mem_add.mpr (.inr hz)))
    rw [card_add,sum_add]
    omega
  | @attach b c x y u v bl _ ih =>
    rcases divides_cons.mp hd with ⟨hxy,hdiv⟩
    have hu : Divides 2 u := fun z hz => hdiv z (mem_add.mpr (.inl hz))
    have hx : 2 ∣ x := (Nat.dvd_add_left hu.sum).mp (by simpa only [sum_cons] using bl.even)
    have ha := bl.dense_even (divides_cons.mpr ⟨hx,hu⟩)
    have ho := bl.order
    specialize ih (divides_cons.mpr ⟨(Nat.dvd_add_right hx).mp hxy,
      fun z hz => hdiv z (mem_add.mpr (.inr hz))⟩)
    simp only [card_cons,card_add,sum_cons,sum_add] at ha ho ih ⊢
    omega

theorem Parts.leaves (h : Parts b c s) :
    s.count 1 ≤ 2*b ∧ (s.card = s.count 1 ∨ s.count 1 + 2 ≤ 2*b) := by
  induction h with
  | empty => simp
  | @isolated b c u v bl _ ih =>
    have := count_le_card 1 v
    rw [count_add,card_add]
    rcases bl.no_leaves with he | rfl
    · omega
    simp only [count_cons_self,count_zero,card_cons,card_zero]
    omega
  | @attach b c x y u v bl hr ih =>
    have hx := bl.end.1
    have hy := hr.positive y (mem_cons_self ..)
    have ht : v.count 1 + 1 ≤ 2*b := by
      have hl := count_le_card 1 v
      rw [card_cons,count_cons] at ih
      split at ih <;> omega
    rw [count_cons_of_ne (by omega),count_add]
    rcases bl.no_leaves with he | he
    · rw [count_cons] at he
      omega
    have hcard := congrArg card he
    simp only [card_cons,card_zero] at hcard
    have := count_le_card 1 u
    omega

theorem Parts.connected_leaves (h : Parts b c s) (he : 1 = c) :
    s.count 1 ≤ b+1 ∧ (s.card = s.count 1 ∨ s.count 1 ≤ b) ∧
    (2*s.card ≤ s.sum → s.count 1 + 1 ≤ b) := by
  induction h with
  | empty => omega
  | @isolated b c u v bl hr _ =>
    have hc : c = 0 := by omega
    subst c
    obtain ⟨rfl,rfl⟩ := hr.zero
    rw [add_zero]
    rcases bl.no_leaves with h1 | rfl
    · omega
    simp
  | @attach b c x y u v bl hr ih =>
    specialize ih he
    have hx := bl.end.1
    have hy := hr.positive y (mem_cons_self ..)
    rw [count_cons_of_ne (by omega),count_add,card_cons,card_add,sum_cons,sum_add]
    rw [count_cons,card_cons,sum_cons] at ih
    have hv : v.count 1 ≤ b := by
      have := count_le_card 1 v
      split at ih <;> omega
    rcases bl.no_leaves with h1 | h1
    · rw [count_cons] at h1
      omega
    have hc := congrArg card h1
    have hs := congrArg sum h1
    simp only [sum_cons,sum_zero,card_cons,card_zero] at hs hc
    have := count_le_card 1 u
    split at ih <;> omega

def RootBound (s : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ z ∈ s, 2*z + 2*s.card ≤ s.sum + 2*b + 2

def LeafBound (s : Multiset ℕ) : ℕ :=
  (s.count 1 + 1)/2 + if s.count 1 + 2 ≤ s.card then 1 else 0

theorem Parts.leaf_bound (h : Parts b c s) : LeafBound s ≤ b := by
  have := h.leaves
  unfold LeafBound
  split <;> omega

theorem two_vertex_block {a b : ℕ} (h : Block (a ::ₘ b ::ₘ 0)) : a = b := by
  have hm := h.maximum
  simp at hm
  omega

theorem triangle_block {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Block ((x+y) ::ₘ (y+z) ::ₘ (z+x) ::ₘ 0) := by
  constructor <;> simp [Positive] <;> omega

theorem triangle_degrees (h : Block s) (hn : s.card = 3) : Triangle s := by
  apply order_three hn h.even
  intro z hz
  have := h.maximum z hz
  exact ⟨h.positive z hz,by omega⟩

theorem Tree.parts (h : Tree s) : Parts (s.card-1) 1 s := by
  induction h with
  | pair x hx => simpa using (bundle hx).single
  | leaf hx _ _ ih =>
    simpa only [card_cons,Nat.add_sub_cancel] using Parts.leaf hx ih

theorem Triangle.parts (h : Triangle s) : Parts (s.card-2) 1 s := by
  induction h with
  | core _ _ _ ha hb hc => simpa using (triangle_block ha hb hc).single
  | @leaf t x y hx _ ht ih =>
    have hcard := ht.necessary.1
    have hp := Parts.leaf hx ih
    simp only [card_cons] at hp hcard ⊢
    convert hp using 1
    omega

end SeparableParts
