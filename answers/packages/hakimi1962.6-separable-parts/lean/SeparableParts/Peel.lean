module

public import SeparableParts.Hubs

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {x y a b c D : ℕ}

theorem peel_even (hx : x < D) (h : 2 ∣ (x ::ₘ D ::ₘ s).sum) :
    2 ∣ ((D-x) ::ₘ s).sum := by
  simp only [sum_cons] at *
  omega

theorem reattach (hx : 0 < x) (hd : x < D) (h : Triangle ((D-x) ::ₘ s)) :
    Triangle (x ::ₘ D ::ₘ s) := by
  have he := Triangle.leaf hx (Nat.sub_pos_of_lt hd) h
  rwa [Nat.add_sub_of_le hd.le] at he

theorem order_three (hn : s.card = 3) (h2 : 2 ∣ s.sum) (hs : Strict s) :
    Triangle s := by
  obtain ⟨a,t,rfl⟩ := exists_head (s:=s) (by omega)
  rw [card_cons] at hn
  obtain ⟨b,t,rfl⟩ := exists_head (s:=t) (by omega)
  rw [card_cons] at hn
  obtain ⟨c,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
  obtain ⟨m,hm⟩ := h2
  simp [Strict] at hs hm
  have h := Triangle.core (m-b) (m-c) (m-a) (by omega) (by omega) (by omega)
  rwa [show m-b+(m-c) = a by omega, show m-c+(m-a) = b by omega,
       show m-a+(m-b) = c by omega] at h

theorem ordered (hn : 2 ≤ s.card) :
    ∃ x D t, s = x ::ₘ D ::ₘ t ∧ x ≤ D ∧ ∀ z ∈ t, x ≤ z ∧ z ≤ D := by
  obtain ⟨x,u,rfl,h⟩ := take_min (s:=s) (by omega)
  rw [card_cons] at hn
  obtain ⟨D,t,rfl,h'⟩ := take_max (s:=u) (by omega)
  exact ⟨x,D,t,rfl,h D (mem_cons_self ..),
    fun z hz => ⟨h z (mem_cons_of_mem hz),h' z hz⟩⟩

theorem budget_nonconstant (hn : 4 ≤ (x ::ₘ D ::ₘ s).card) (hx : 0 < x) (h : x ≤ D)
    (hs : ∀ z ∈ s, x ≤ z ∧ z ≤ D) (hr : Budget (x ::ₘ D ::ₘ s)) : x < D := by
  by_contra! h'
  obtain rfl := le_antisymm h h'
  have he := eq_replicate_of_mem (s:=s) (a:=x) (fun z hz => le_antisymm
    (hs z hz).2 (hs z hz).1)
  rw [he] at hr
  specialize hr x hx (by simp [Divides,mem_replicate])
  simp [Room] at hr
  simp only [card_cons] at hn
  nlinarith [hr.1, Nat.mul_le_mul_right x hn]

theorem order_four (hn : s.card = 4) (h2 : 2 ∣ s.sum) (hs : Strict s)
    (hb : ¬Blocked s)
    (hvar : ∃ u ∈ s, ∃ v ∈ s, u < v) : Triangle s := by
  obtain ⟨x,D,t,rfl,h,ht⟩ := ordered (s:=s) (by omega)
  have hx := (hs x (mem_cons_self ..)).1
  have hD := (hs D (by simp)).2
  simp only [sum_cons] at hD
  simp only [card_cons] at hn
  obtain ⟨a,u,rfl⟩ := exists_head (s:=t) (by omega)
  rw [card_cons] at hn
  obtain ⟨b,rfl⟩ := card_eq_one.mp (show u.card = 1 by omega)
  simp at ht hD
  have hl : x < D := by
    rcases hvar with ⟨u,hu,v,hv,hlt⟩
    simp at hu hv
    omega
  apply reattach hx hl
  refine order_three (by simp) (peel_even hl h2) ?_
  have ex : ¬ (a = x ∧ b = D) := by
    rintro ⟨rfl,rfl⟩
    apply hb
    refine ⟨a,b-a,1,1,hx,by omega,by decide,by decide,?_⟩
    change a ::ₘ b ::ₘ a ::ₘ b ::ₘ 0 = _
    simp only [show b-a+a = b by omega,one_mul,replicate_succ,replicate_zero,cons_swap]
  have ey : ¬ (b = x ∧ a = D) := by
    rintro ⟨rfl,rfl⟩
    apply hb
    refine ⟨b,a-b,1,1,hx,by omega,by decide,by decide,?_⟩
    change b ::ₘ a ::ₘ a ::ₘ b ::ₘ 0 = _
    simp only [show a-b+b = a by omega,one_mul,replicate_succ,replicate_zero,cons_swap]
  simp [Strict]
  omega

theorem four_unique (hn : (x ::ₘ s).card = 4) (hl : ∀ z ∈ s, x < z)
    (h2 : 2 ∣ (x ::ₘ s).sum) (hs : Strict (x ::ₘ s)) : Triangle (x ::ₘ s) := by
  obtain ⟨y,hy⟩ := exists_mem_of_ne_zero
    (card_pos.mp (show 0 < s.card by rw [card_cons] at hn; omega))
  exact order_four hn h2 hs (free_minimum hl)
    ⟨x,mem_cons_self ..,y,mem_cons_of_mem hy,hl y hy⟩

theorem peel_strict (hn : 3 ≤ s.card) (hx : 0 < x) (hD : x < D)
    (ho : ∀ z ∈ s, x ≤ z ∧ z ≤ D) (hs : Strict (x ::ₘ D ::ₘ s)) :
    Strict ((D-x) ::ₘ s) := by
  have ht := (hs D (by simp)).2
  simp only [sum_cons] at ht
  intro z hz
  rw [sum_cons]
  rcases mem_cons.mp hz with rfl | hz
  · omega
  have hz' := ho z hz
  obtain ⟨t,rfl⟩ := exists_cons_of_mem hz
  have hsum := card_mul_le (s:=t) (x:=x) (fun v hv => (ho v (mem_cons_of_mem hv)).1)
  rw [card_cons] at hn
  have hl := Nat.mul_le_mul_right x (show 2 ≤ t.card by omega)
  rw [sum_cons]
  omega

theorem alternate_strict (h : x < y) (hD : y ≤ D)
    (ho : ∀ z ∈ s, x ≤ z ∧ z ≤ D) (hx : 0 < x)
    (hr : 2*D < ((D-x) ::ₘ y ::ₘ s).sum) :
    Strict ((y-x) ::ₘ D ::ₘ s) := by
  intro z hz
  simp only [sum_cons] at hr ⊢
  simp only [mem_cons] at hz
  rcases hz with rfl | rfl | hz
  · omega
  · omega
  have := ho z hz
  omega

theorem room_of_many {g : ℕ} (hg : 0 < g) (hy : g ≤ y)
    (ho : ∀ z ∈ s, 2*g ≤ z) : Room (y ::ₘ s) g := by
  have hsum := card_mul_le ho
  unfold Room
  rw [sum_cons, card_cons]
  constructor <;> linarith

theorem room_of_divides {g : ℕ} (hg : 0 < g) (hx : 0 < x) (h : x < y)
    (ho : ∀ z ∈ s, x ≤ z) (hr : Budget (x ::ₘ y ::ₘ s))
    (hd : Divides g ((y-x) ::ₘ s)) (hxg : g ∣ x) :
    Room ((y-x) ::ₘ s) g := by
  rcases divides_cons.mp hd with ⟨hd',hd''⟩
  specialize hr g hg (divides_cons.mpr ⟨hxg,divides_cons.mpr
    ⟨(Nat.dvd_sub_iff_left h.le hxg).mp hd',hd''⟩⟩)
  by_cases he : g = x
  · subst x
    simp only [Room,card_cons,sum_cons] at hr ⊢
    have hl := Nat.sub_add_cancel h.le
    constructor
    · linarith [hr.1]
    · intro he
      apply hr.2
      linarith
  have h2 := next_multiple hxg hx he
  exact room_of_many hg (Nat.le_of_dvd (by omega) hd') (fun z hz => h2.trans (ho z hz))

theorem alternate_even (h : x < y) (h2 : 2 ∣ (x ::ₘ D ::ₘ y ::ₘ s).sum) :
    2 ∣ ((y-x) ::ₘ D ::ₘ s).sum := by
  rw [cons_swap D] at h2
  exact peel_even h h2

theorem alternate_attach (hx : 0 < x) (h : x < y) (ht : Triangle ((y-x) ::ₘ D ::ₘ s)) :
    Triangle (x ::ₘ D ::ₘ y ::ₘ s) := by
  rw [cons_swap D]
  exact reattach hx h ht

end SeparableParts
