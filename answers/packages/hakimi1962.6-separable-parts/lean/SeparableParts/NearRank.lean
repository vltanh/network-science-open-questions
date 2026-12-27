module

public import SeparableParts.Maximum

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {m D x y a p i j : ℕ}

theorem double_star (ha : 0 < a) (hp : 0 < p) (i j : ℕ) :
    Parts (i+j+1) 1 ((p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a) := by
  have hi : Positive (replicate i a) := by simp [Positive,mem_replicate,ha]
  have hj : Positive (replicate j a) := by simp [Positive,mem_replicate,ha]
  have ht := (bundle hp).single.star hi
  rw [cons_add,zero_add,cons_swap] at ht
  have hu := ht.star hj
  rw [cons_add,cons_swap (p+(replicate j a).sum),← replicate_add] at hu
  simpa [add_comm,add_left_comm,add_assoc] using hu

theorem blocked_pair (h : Blocked s) : Parts (s.card-2) 2 s := by
  obtain ⟨a,p,i,j,ha,hp,hi,hj,rfl⟩ := h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  have ht := Parts.isolated (bundle ha) (double_star ha (show 0 < p+a by omega) i j)
  rw [cons_add,cons_add,zero_add] at ht
  rw [show p+(1+i)*a = p+a+i*a by ring, show p+(1+j)*a = p+a+j*a by ring,
      show 1+i+(1+j) = i+j+1+1 by omega,card_cons,card_cons,card_replicate,
      replicate_succ,replicate_succ]
  simp only [cons_swap] at ht ⊢
  exact ht

theorem strict_order_four (hn : s.card = 4) (h2 : 2 ∣ s.sum) (hs : Strict s) :
    Attains s (s.card-2) := by
  obtain ⟨x,D,t,rfl,h,ho⟩ := ordered (s:=s) (by omega)
  by_cases he : x = D
  · have hr : t = replicate 2 x := by
      apply eq_replicate.mpr
      simp only [card_cons] at hn
      refine ⟨by omega,?_⟩
      intro z hz
      have := ho z hz
      omega
    have hx := (hs x (mem_cons_self ..)).1
    rw [hn,hr,← he,← replicate_succ,← replicate_succ]
    exact ⟨_,many_pairs hx 2⟩
  by_cases hb : Blocked (x ::ₘ D ::ₘ t)
  · exact ⟨_,blocked_pair hb⟩
  have ht := order_four hn h2 hs hb ⟨x,by simp,D,by simp,by omega⟩
  exact ⟨_,ht.parts⟩

theorem scaled_near {s : Multiset ℕ} {g : ℕ}
    (hn : 3 ≤ s.card) (hg : 0 < g) (hs : Strict s)
    (hd : Divides g s) (he : s.sum+2*g = 2*s.card*g) : Attains s (s.card-2) := by
  have h2 : 2 ∣ s.sum := by
    rw [mul_assoc] at he
    omega
  by_cases h3 : s.card = 3
  · exact ⟨_,(order_three h3 h2 hs).parts⟩
  by_cases h4 : s.card = 4
  · exact strict_order_four h4 h2 hs
  obtain ⟨x,D,t,rfl,h,ho⟩ := ordered (s:=s) (by omega)
  have hx := (hs x (mem_cons_self ..)).1
  have hmin : x = g := by
    by_contra! hf
    have h2g := next_multiple (hd _ (mem_cons_self ..)) hx hf.symm
    have hl : ∀ z ∈ x ::ₘ D ::ₘ t, 2*g ≤ z := by
      intro z hz
      simp only [mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact h2g
      · exact h2g.trans h
      exact h2g.trans (ho z hz).1
    linarith [card_mul_le hl]
  subst x
  have hl : g < D := by
    by_contra! hf
    have ht := sum_le_card_nsmul (g ::ₘ D ::ₘ t) g (fun z hz => by
      simp only [mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · omega
      · omega
      have := ho z hz
      omega)
    simp only [show ∀ k : ℕ, k • g = k*g by simp] at ht
    linarith [Nat.mul_le_mul_right g hn]
  simp only [card_cons] at hn h3 h4
  have hs' := peel_strict (by omega) hg hl ho hs
  simp only [divides_cons] at hd
  have hd' := divides_cons.mpr ⟨Nat.dvd_sub hd.2.1 (dvd_refl _),hd.2.2⟩
  have he' : ((D-g) ::ₘ t).sum+2*g = 2*((D-g) ::ₘ t).card*g := by
    simp only [sum_cons,card_cons] at he ⊢
    linarith [Nat.sub_add_cancel hl.le]
  obtain ⟨c,hc⟩ := scaled_near (by rw [card_cons];omega) hg hs' hd' he'
  have ht := Parts.leaf hg hc
  rw [Nat.add_sub_of_le hl.le,card_cons] at ht
  refine ⟨c,?_⟩
  simp only [card_cons]
  convert ht using 1
  omega
termination_by s.card
decreasing_by simp_all only [card_cons]; omega

theorem near_rank_iff (d : Degrees s m D) :
    Attains s (s.card-2) ↔ D < m ∧ 2*s.card ≤ s.sum/s.gcd + 4 := by
  have hn := d.order
  constructor
  · rintro ⟨c,h⟩
    have := h.hub D d.top
    have := d.total
    refine ⟨by omega,?_⟩
    rcases h.rank_two hn (by omega) with ⟨_,ht⟩ | ⟨_,ht⟩
    · have := ht.scaled_bound
      omega
    omega
  rintro ⟨hm,hh⟩
  have hs : Strict s := by
    intro z hz
    have := d.dominates z hz
    rw [d.total]
    exact ⟨d.positive z hz,by omega⟩
  have h3 : 3 ≤ s.card := by
    by_contra! h
    obtain ⟨x,t,rfl⟩ := exists_head (s:=s) (by omega)
    obtain ⟨y,rfl⟩ := card_eq_one.mp (show t.card = 1 by rw [card_cons] at h hn;omega)
    simp [Strict] at hs
    omega
  by_cases he : s.sum/s.gcd = 2*s.card-4
  · exact ⟨_,scaled d (by omega) (by omega)⟩
  by_cases hr : s.sum/s.gcd = 2*s.card-2
  · have hd : Divides s.gcd s := fun _ hz => Multiset.gcd_dvd hz
    have ht := Nat.mul_div_cancel' hd.sum
    rw [hr,mul_comm,Nat.sub_mul] at ht
    exact scaled_near h3 d.gcd_pos hs hd (by
      have := Nat.mul_le_mul_right s.gcd (show 2 ≤ 2*s.card by omega)
      omega)
  by_cases hb : Blocked s
  · exact ⟨_,blocked_pair hb⟩
  have ht := (triangle_normalized s).mpr ⟨h3,d.even,hs,by omega,hr,hb⟩
  exact ⟨_,ht.parts⟩

theorem connected_near_iff (d : Degrees s m D) :
    Parts (s.card-2) 1 s ↔ D < m ∧ 2*s.card ≤ s.sum/s.gcd + 3 ∧
      s.sum/s.gcd ≠ 2*s.card-2 ∧ ¬Blocked s := by
  have hn := d.order
  constructor
  · intro h
    have hm := ((near_rank_iff d).mp ⟨_,h⟩).1
    have ht := h.triangle rfl (by omega)
    obtain ⟨_,_,_,_,hr,hb⟩ := (triangle_normalized s).mp ht
    exact ⟨hm,ht.scaled_bound,hr,hb⟩
  rintro ⟨hm,hh,hr,hb⟩
  obtain ⟨c,h⟩ := (near_rank_iff d).mpr ⟨hm,by omega⟩
  have h3 : 3 ≤ s.card := by
    have hp : ∀ {b c : ℕ}, Parts b c s → 0 < b := by
      rintro b c h'
      cases h' with
      | empty => simp at hn
      | isolated => omega
      | attach => omega
    have := hp h
    omega
  have hs : Strict s := by
    intro z hz
    have := d.dominates z hz
    rw [d.total]
    exact ⟨d.positive z hz,by omega⟩
  exact ((triangle_normalized s).mpr ⟨h3,d.even,hs,by omega,hr,hb⟩).parts

end SeparableParts
