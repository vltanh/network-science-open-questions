module

public import SeparableParts.SmallCounts

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {x y m D q n b : ℕ}

def Low (s : Multiset ℕ) (m D b : ℕ) : Prop :=
  leastCount s m D ≤ b ∧ b+3 ≤ s.card ∧ b ≤ m ∧
  (Divides 2 s → 2*b ≤ m)

theorem spare_leaf (h : 1 < D) (hn : 0 < t.card) (hp : Positive t) :
    ∃ y u, 1 ::ₘ D ::ₘ t = 1 ::ₘ y ::ₘ u ∧ 1 < y ∧ ¬Divides 2 ((y-1) ::ₘ u) := by
  by_cases hd : Divides 2 ((D-1) ::ₘ t)
  · obtain ⟨z,u,rfl⟩ := exists_head hn
    simp only [divides_cons] at hd
    have := hp z (mem_cons_self ..)
    exact ⟨z,D ::ₘ u,by rw [cons_swap D],by omega,by simp only [divides_cons];omega⟩
  exact ⟨D,t,rfl,h,hd⟩

theorem leaf_step (d : Degrees (1 ::ₘ y ::ₘ t) m D)
    (hy : 1 < y) (hd : ¬Divides 2 ((y-1) ::ₘ t))
    (hl : leastCount (1 ::ₘ y ::ₘ t) m D < b)
    (hn : b+3 ≤ (1 ::ₘ y ::ₘ t).card) (hm : b ≤ m) :
    ∃ z, Degrees ((y-1) ::ₘ t) (m-1) z ∧ Low ((y-1) ::ₘ t) (m-1) z (b-1) := by
  have hd' := d.dominates y (by simp)
  have hk : D < m := by unfold leastCount at hl;omega
  have hs := d.total
  simp only [sum_cons] at hs
  have hp := d.positive
  simp only [positive_cons] at hp
  have hmax : ∀ z ∈ (y-1) ::ₘ t, z ≤ D := by
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    exact d.dominates z (by simp [hz])
  simp only [card_cons] at hn
  obtain ⟨z,e⟩ := degrees_of_bound (s:=(y-1) ::ₘ t) (m:=m-1)
      (by rw [card_cons];omega) (positive_cons.mpr ⟨by omega,hp.2.2⟩)
      (by rw [sum_cons]; omega) (fun z hz => (hmax z hz).trans (by omega))
  refine ⟨z,e,?_,by rw [card_cons];omega,by omega,fun h => (hd h).elim⟩
  have := hmax z e.top
  unfold leastCount LeafBound at hl ⊢
  simp only [card_cons,count_cons_self,count_cons] at hl ⊢
  split_ifs at hl ⊢ <;> omega

theorem large_step (d : Degrees (x ::ₘ D ::ₘ t) m D) (hx : 2 ≤ x) (hD : x < D)
    (ho : ∀ z ∈ t, x ≤ z ∧ z ≤ D) (hb : 2 ≤ b)
    (hl : leastCount (x ::ₘ D ::ₘ t) m D < b)
    (hn : b+3 ≤ (x ::ₘ D ::ₘ t).card)
    (hd : Divides 2 (x ::ₘ D ::ₘ t) → 2*b ≤ m) :
    Attains (x ::ₘ D ::ₘ t) b ∨
      ∃ z, Degrees ((D-x) ::ₘ t) (m-x) z ∧ Low ((D-x) ::ₘ t) (m-x) z (b-1) := by
  simp only [card_cons] at hn
  obtain ⟨z,e⟩ := degree_peel d (by omega) hD (fun z hz => (ho z hz).1)
  rcases peeled_lower d e hx (by omega) hD ho hb hl with hh | hh
  · right
    refine ⟨z,e,hh,by rw [card_cons]; omega,?_,?_⟩
    · have hs := e.total
      rw [sum_cons] at hs
      have := card_mul_le (s:=t) (x:=2) (fun z hz => hx.trans (ho z hz).1)
      omega
    intro he
    simp only [divides_cons] at he
    by_cases hx2 : x=2
    · subst x
      have h' := hd (divides_cons.mpr ⟨dvd_refl _,divides_cons.mpr
        ⟨(Nat.dvd_sub_iff_left hD.le (dvd_refl _)).mp he.1,he.2⟩⟩)
      omega
    have ht := card_mul_le (s:=t) (x:=4) (fun z hz => by
      have := (ho z hz).1
      have := he.2 z hz
      omega)
    have hs := e.total
    rw [sum_cons] at hs
    omega
  exact .inl hh

theorem regular_fill {n b : ℕ} (hq : 3 ≤ q) (hb : 1 ≤ b)
    (hn : b+3 ≤ n) (he : 2 ∣ n*q) :
    Attains (replicate n q) b := by
  by_cases hb1 : b = 1
  · subst b
    have ht := close_block (s:=replicate n q) (x:=q)
      (by rw [card_replicate];omega) (by omega) (by simp [mem_replicate]) (by simpa)
    exact ⟨_,ht.single⟩
  by_cases ht : b+3 = n
  · rw [show b = n-3 by omega]
    exact ⟨_,regular (by omega) hq he⟩
  have he' : 2 ∣ (n-2)*q := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right q (show 2 ≤ n by omega)
    omega
  obtain ⟨c,hc⟩ := regular_fill (n:=n-2) (b:=b-1) hq (by omega) (by omega) he'
  have hw := Parts.isolated (bundle (x:=q) (by omega)) hc
  rw [cons_add,cons_add,zero_add,← replicate_succ,← replicate_succ,
      show n-2+1+1=n by omega,Nat.sub_add_cancel hb] at hw
  exact ⟨_,hw⟩
termination_by b
decreasing_by omega

theorem constant_low (d : Degrees s m D) (h : ∀ z ∈ s, z = D) (ht : Low s m D b) :
    Attains s b := by
  obtain ⟨hl,hn,hm,hd⟩ := ht
  have hD := d.positive D d.top
  have he := eq_replicate_of_mem h
  have hs := congrArg sum he
  simp [d.total] at hs
  have hb : 1 ≤ b := by
    have := d.order
    unfold leastCount LeafBound at hl
    split at hl <;> omega
  by_cases h1 : D=1
  · subst D
    rw [mul_one] at hs
    have hq : b=m := by unfold leastCount at hl;omega
    rw [hq,he,← hs]
    exact ⟨_,many_pairs (by decide) m⟩
  by_cases h2 : D=2
  · subst D
    have hu := hd (fun z hz => by rw [h z hz])
    rw [he]
    exact cycles hb (by omega)
  rw [he]
  exact regular_fill (by omega) hb hn (by omega)

end SeparableParts
