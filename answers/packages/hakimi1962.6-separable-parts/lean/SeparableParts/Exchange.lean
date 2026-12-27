module

public import SeparableParts.Peel

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {x y D g : ℕ}

theorem narrow_step {a b : ℕ} (ha : g ∣ a) (hb : g ∣ b) (h : a < b) :
    a+g ≤ b := by
  have := Nat.le_of_dvd (show 0 < b-a by omega) (Nat.dvd_sub hb ha)
  omega

theorem small_exchange (h : x < D) (hx : x < g)
    (hd : Divides g ((D-x) ::ₘ s)) (ho : ∀ z ∈ s, x ≤ z) (hp : 0 < x)
    (hs : Strict ((D-x) ::ₘ s)) (hr : ((D-x) ::ₘ s).sum ≤ 2*D) :
    Room ((D-x) ::ₘ s) g := by
  have hd' := (divides_cons.mp hd).2
  have ha : s.card*g ≤ s.sum := card_mul_le (fun z hz =>
    Nat.le_of_dvd (hp.trans_le (ho z hz)) (hd' z hz))
  have hb := hd.sum
  have ht := (hs _ (mem_cons_self ..)).2
  simp only [Room,card_cons,sum_cons] at hb hr ht ⊢
  have hc : g ∣ 2*s.card*g := dvd_mul_left _ _
  constructor
  · by_contra! hf
    have hl : D-x+s.sum+g < 2*s.card*g := by linarith
    have hk := narrow_step (Nat.dvd_add hb (dvd_refl _)) hc hl
    linarith [Nat.sub_add_cancel h.le]
  intro he
  have hl : s.card*g < s.sum := by linarith
  have hk := narrow_step (dvd_mul_left g s.card) hd'.sum hl
  linarith [Nat.sub_add_cancel h.le]

theorem large_exchange (hn : 3 ≤ s.card) (h : x < D) (hx : g ≤ x)
    (hg : 0 < g) (hnd : ¬g ∣ x) (hd : Divides g ((D-x) ::ₘ s))
    (ho : ∀ z ∈ s, x ≤ z) (hr : ((D-x) ::ₘ s).sum ≤ 2*D) :
    Room ((D-x) ::ₘ s) g := by
  have hd' := (divides_cons.mp hd).2
  have hm : ∀ z ∈ s, 2*g ≤ z := by
    intro z hz
    have hl := ho z hz
    refine next_multiple (hd' z hz) (by omega) ?_
    intro he
    exact hnd (by rw [show x = g by omega])
  obtain ⟨z,t,rfl⟩ := exists_head (s:=s) (by omega)
  have hz := ho z (mem_cons_self ..)
  have ha := card_mul_le (s:=t) (x:=2*g) (fun v hv => hm v (mem_cons_of_mem hv))
  rw [card_cons] at hn
  have hk := Nat.mul_le_mul_right g (show 2 ≤ t.card by omega)
  simp only [Room,card_cons,sum_cons] at hr ⊢
  constructor <;> linarith [Nat.sub_add_cancel h.le]

theorem failed_peel (hn : 3 ≤ s.card) (h : x < D) (hx : 0 < x)
    (ho : ∀ z ∈ s, x ≤ z) (hs : Strict ((D-x) ::ₘ s)) (hr : Budget (x ::ₘ D ::ₘ s))
    (hf : ¬Budget ((D-x) ::ₘ s)) :
    2*D < ((D-x) ::ₘ s).sum ∧ (∀ z ∈ s, x < z) ∧
      ∃ g, 0 < g ∧ ¬g ∣ x ∧ Divides g ((D-x) ::ₘ s) := by
  unfold Budget at hf
  push Not at hf
  obtain ⟨g,hg,hd,hnr⟩ := hf
  have hnd : ¬g ∣ x := fun he => hnr (room_of_divides hg hx h ho hr hd he)
  refine ⟨?_,?_,g,hg,hnd,hd⟩
  · by_contra! hw
    rcases lt_or_ge x g with hl | hl
    · exact hnr (small_exchange h hl hd ho hx hs hw)
    exact hnr (large_exchange hn h hl hg hnd hd ho hw)
  intro z hz
  exact (ho z hz).lt_of_ne (fun he => hnd (he.symm ▸ (divides_cons.mp hd).2 z hz))

theorem exchange_room (hn : 0 < s.card) (h : x < D) (hy : x < y)
    (hnd : ¬g ∣ x) (hd : Divides g ((D-x) ::ₘ y ::ₘ s))
    (ho : ∀ z ∈ s, y ≤ z ∧ z ≤ D) (f : ℕ)
    (hdiv : Divides f ((y-x) ::ₘ D ::ₘ s)) :
    (2*((y-x) ::ₘ D ::ₘ s).card - 1)*f ≤ ((y-x) ::ₘ D ::ₘ s).sum := by
  simp only [divides_cons] at hdiv hd
  have hgf : ¬g ∣ f := fun e => hnd ((Nat.dvd_sub_iff_right h.le
    (dvd_trans e hdiv.2.1)).mp hd.1)
  have hk : ∀ z ∈ s, 2*f ≤ z := by
    intro z hz
    have hl := (ho z hz).1
    exact next_multiple (hdiv.2.2 z hz) (by omega)
      (fun he => hgf (he.symm ▸ hd.2.2 z hz))
  obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp hn)
  have hD := (hk z hz).trans (ho z hz).2
  have hmin := Nat.le_of_dvd (show 0 < y-x by omega) hdiv.1
  have hs := card_mul_le hk
  simp only [card_cons, sum_cons]
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  linarith

theorem unique_exchange (hx : 0 < x) (hl : x < y) (hy : y ≤ D) (ho : ∀ z ∈ s, y ≤ z) :
    ∀ z ∈ D ::ₘ s, y-x < z := by
  intro z hz
  rcases mem_cons.mp hz with rfl | hz
  · omega
  have := ho z hz
  omega

theorem alternate_test (hn : 2 ≤ s.card) (hx : 0 < x) (hy : x < y) (hD : y ≤ D)
    (ho : ∀ z ∈ s, y ≤ z ∧ z ≤ D)
    (hr : 2*D < ((D-x) ::ₘ y ::ₘ s).sum)
    (h2 : 2 ∣ (x ::ₘ D ::ₘ y ::ₘ s).sum)
    (hb : Budget ((y-x) ::ₘ D ::ₘ s)) :
    Test ((y-x) ::ₘ D ::ₘ s) := by
  refine ⟨by simp; omega, alternate_even hy h2, ?_, hb, ?_⟩
  · exact alternate_strict hy hD
      (fun z hz => ⟨hy.le.trans (ho z hz).1,(ho z hz).2⟩) hx hr
  exact free_minimum (unique_exchange hx hy hD (fun z hz => (ho z hz).1))

theorem exchange_test (hn : 3 ≤ s.card) (h : x < D) (hx : 0 < x)
    (ho : ∀ z ∈ s, x ≤ z ∧ z ≤ D) (hs : Strict ((D-x) ::ₘ s))
    (hr : Budget (x ::ₘ D ::ₘ s)) (hf : ¬Budget ((D-x) ::ₘ s))
    (h2 : 2 ∣ (x ::ₘ D ::ₘ s).sum) :
    ∃ y t, s = y ::ₘ t ∧ x < y ∧ Test ((y-x) ::ₘ D ::ₘ t) := by
  obtain ⟨ha,hm,g,_,hnd,hd⟩ :=
    failed_peel hn h hx (fun z hz => (ho z hz).1) hs hr hf
  obtain ⟨y,t,rfl,ht⟩ := take_min (s:=s) (by omega)
  have hy := hm y (mem_cons_self ..)
  have hyo := (ho y (mem_cons_self ..)).2
  rw [card_cons] at hn
  have hz : ∀ z ∈ t, y ≤ z ∧ z ≤ D :=
    fun z hz => ⟨ht z hz,(ho z (mem_cons_of_mem hz)).2⟩
  refine ⟨y,t,rfl,hy,alternate_test (by omega) hx hy hyo hz ha h2 ?_⟩
  intro f hf hdiv
  have hs' := exchange_room (by omega) h hy hnd hd hz f hdiv
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add,one_mul] at hs'
  unfold Room
  omega

end SeparableParts
