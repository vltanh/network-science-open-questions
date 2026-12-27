module

public import SeparableParts.Blocks

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {b c x y : ℕ}

theorem Tree.plant {u : Multiset ℕ} (h : Tree t) (hg : Triangle (x ::ₘ s)) (hx : 0 < x)
    (ht : t = y ::ₘ u) : Triangle ((x+y) ::ₘ (s+u)) := by
  induction h generalizing s x y u with
  | pair z hz =>
    have hy : y ∈ z ::ₘ z ::ₘ 0 := by rw [ht];simp
    simp at hy
    subst y
    have he := (cons_inj_right _).mp ht
    rw [← he,add_cons,add_zero,cons_swap (x+z),add_comm x z]
    exact Triangle.leaf hz hx hg
  | @leaf t a d ha hd _ ih =>
    have hm : y ∈ a ::ₘ (a+d) ::ₘ t := by rw [ht];simp
    rcases mem_cons.mp hm with rfl | hm
    · have he := (cons_inj_right _).mp ht
      have hh := ih (Triangle.leaf ha hx hg) ha (y:=d) rfl
      rw [cons_add,cons_swap (y+d),add_comm y x] at hh
      rwa [← he,add_cons]
    rcases mem_cons.mp hm with he | hm
    · subst y
      rw [cons_swap a] at ht
      rw [← (cons_inj_right _).mp ht,add_cons,cons_swap (x+(a+d))]
      rw [show x+(a+d) = a+(x+d) by omega]
      exact Triangle.leaf ha (by omega) (ih hg hx (y:=d) rfl)
    obtain ⟨w,rfl⟩ := exists_cons_of_mem hm
    rw [cons_swap (a+d) y,cons_swap a y] at ht
    have hh := ih hg hx (y:=y) (u:=d ::ₘ w) (cons_swap d y w)
    rw [add_cons,cons_swap (x+y)] at hh
    rw [← (cons_inj_right _).mp ht,add_cons,add_cons,cons_swap (x+y) a,
      cons_swap (x+y) (a+d)]
    exact Triangle.leaf ha hd hh

theorem Parts.rank_scale (h : Parts b c s) (hk : s.card = b+c)
    (g : ℕ) (hd : Divides g s) :
    2*b*g ≤ s.sum := by
  induction h with
  | empty => simp
  | @isolated b c u v bl hr ih =>
    rw [card_add] at hk
    have := hr.rank
    have := bl.order
    have hn : u.card = 2 := by omega
    have hu : 2*g ≤ u.sum := by
      have ht := card_mul_le (s:=u) (x:=g) (fun z hz =>
        Nat.le_of_dvd (bl.positive z hz) (hd z (mem_add.mpr (.inl hz))))
      rwa [hn] at ht
    specialize ih (by omega) (fun z hz => hd z (mem_add.mpr (.inr hz)))
    rw [sum_add]
    linarith
  | @attach b c x y u v bl hr ih =>
    have ht := hr.rank
    have ho := bl.order
    simp only [card_cons,card_add] at hk ht ho
    have hu := bl.pair (by rw [card_cons]; omega)
    subst u
    rw [cons_add,zero_add] at hd ⊢
    simp only [divides_cons] at hd
    specialize ih (by rw [card_cons]; omega) (divides_cons.mpr
      ⟨(Nat.dvd_add_right hd.2.1).mp hd.1,hd.2.2⟩)
    have hle := Nat.le_of_dvd bl.end.1 hd.2.1
    simp only [sum_cons] at ih ⊢
    linarith

theorem Parts.tree (h : Parts b c s) (hc : c = 1) (hk : s.card = b+1) : Tree s := by
  induction h with
  | empty => omega
  | @isolated b c u v bl hr _ =>
    have he : c = 0 := by omega
    subst c
    obtain ⟨rfl,rfl⟩ := hr.zero
    rw [add_zero] at hk ⊢
    obtain ⟨x,t,rfl⟩ := exists_head (s:=u) (by omega)
    have hx := bl.end.1
    rw [bl.pair hk]
    exact Tree.pair x hx
  | @attach b c x y u v bl hr ih =>
    have ht := hr.rank
    have ho := bl.order
    simp only [card_cons,card_add] at hk ht ho
    have hu := bl.pair (by rw [card_cons]; omega)
    subst u
    rw [cons_add,zero_add,cons_swap (x+y)]
    exact Tree.leaf bl.end.1 (hr.positive y (mem_cons_self ..)) (ih hc (by rw [card_cons]; omega))

theorem Parts.triangle (h : Parts b c s) (hc : c = 1) (hk : s.card = b+2) :
    Triangle s := by
  induction h with
  | empty => omega
  | @isolated b c u v bl hr _ =>
    have he : c = 0 := by omega
    subst c
    obtain ⟨rfl,rfl⟩ := hr.zero
    rw [add_zero] at hk ⊢
    exact triangle_degrees bl hk
  | @attach b c x y u v bl hr ih =>
    have ht := hr.rank
    have ho := bl.order
    simp only [card_cons,card_add] at hk ht ho
    by_cases h' : u.card = 1
    · have hu := bl.pair (by rw [card_cons]; omega)
      subst u
      rw [cons_add,zero_add,cons_swap (x+y)]
      exact Triangle.leaf bl.end.1 (hr.positive y (mem_cons_self ..)) (ih hc (by rw [card_cons]; omega))
    have hb := triangle_degrees bl (by rw [card_cons]; omega)
    have ht' := hr.tree hc (by rw [card_cons];omega)
    exact ht'.plant hb bl.end.1 rfl

theorem Parts.order (h : Parts b c s) (hc : 0 < c) : 2 ≤ s.card := by
  have hb : 0 < b := by cases h <;> omega
  have := h.rank
  omega

theorem Parts.rank_one (h : Parts b c s) (hn : 2 ≤ s.card) (hk : s.card = b+1) :
    c = 1 ∧ Tree s := by
  have hc : 0 < c := by
    obtain ⟨x,t,rfl⟩ := exists_head (s:=s) (by omega)
    exact h.nonempty
  have := h.rank
  exact ⟨by omega,h.tree (by omega) hk⟩

theorem Parts.rank_two (h : Parts b c s) (hn : 2 ≤ s.card) (hk : s.card = b+2) :
    (c = 1 ∧ Triangle s) ∨ (c = 2 ∧ 2*s.card-4 ≤ s.sum / s.gcd) := by
  obtain ⟨x,t,rfl⟩ := exists_head (s:=s) (by omega)
  have hc := h.nonempty
  have hr := h.rank
  by_cases h1 : c = 1
  · exact .inl ⟨h1,h.triangle h1 hk⟩
  have h2 : c = 2 := by omega
  have hg : 0 < (x ::ₘ t).gcd := by
    by_contra! he
    have hd := Multiset.gcd_dvd (mem_cons_self x t)
    rw [show (x ::ₘ t).gcd = 0 by omega,zero_dvd_iff] at hd
    exact (h.positive _ (mem_cons_self ..)).ne' hd
  right
  refine ⟨h2,?_⟩
  rw [Nat.le_div_iff_mul_le hg, show 2*(x ::ₘ t).card-4 = 2*b by omega]
  exact h.rank_scale (by omega) _ (fun _ hz => Multiset.gcd_dvd hz)

end SeparableParts
