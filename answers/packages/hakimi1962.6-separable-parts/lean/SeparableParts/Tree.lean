module

public import SeparableParts.Peel

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


/-- A positive integer weighting of a tree, built from leaf additions. -/
inductive Tree : Multiset ℕ → Prop
  | pair (x : ℕ) (hx : 0 < x) : Tree (x ::ₘ x ::ₘ 0)
  | leaf {s : Multiset ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
      (t : Tree (y ::ₘ s)) : Tree (x ::ₘ (x+y) ::ₘ s)

def Positive (s : Multiset ℕ) : Prop := ∀ z ∈ s, 0 < z

def Balanced (s : Multiset ℕ) : Prop :=
  ∃ u v : Multiset ℕ, s = u+v ∧ u.sum = v.sum

def Rich (s : Multiset ℕ) : Prop :=
  ∀ g, 0 < g → Divides g s → 2*s.card*g ≤ s.sum + 2*g

def TreeTest (s : Multiset ℕ) : Prop :=
  2 ≤ s.card ∧ Positive s ∧ Balanced s ∧ Rich s

variable {s t u v : Multiset ℕ} {x y g : ℕ}

@[simp] theorem positive_cons : Positive (x ::ₘ s) ↔ 0 < x ∧ Positive s := by
  simp [Positive]

@[simp] theorem positive_add : Positive (s+t) ↔ Positive s ∧ Positive t := by
  simp only [Positive,mem_add]
  grind

@[simp] theorem positive_zero : Positive 0 := by simp [Positive]

theorem Balanced.pointed (h : Balanced (y ::ₘ s)) :
    ∃ u v, s = u+v ∧ y + u.sum = v.sum := by
  obtain ⟨u,v,he,hs⟩ := h
  have hm : y ∈ u+v := by rw [← he]; simp
  rcases mem_add.mp hm with hu | hv
  · obtain ⟨t,rfl⟩ := exists_cons_of_mem hu
    rw [cons_add] at he
    exact ⟨t,v,(cons_inj_right _).mp he,by simpa only [sum_cons] using hs⟩
  obtain ⟨t,rfl⟩ := exists_cons_of_mem hv
  rw [add_comm,cons_add] at he
  exact ⟨t,u,(cons_inj_right _).mp he,by simpa only [sum_cons] using hs.symm⟩

theorem rich_gcd (hn : 2 ≤ s.card) (hp : Positive s) :
    Rich s ↔ 2*s.card - 2 ≤ s.sum / s.gcd := by
  obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp (show 0 < s.card by omega))
  have hg : 0 < s.gcd := by
    by_contra! h'
    have hd := Multiset.gcd_dvd hz
    rw [show s.gcd = 0 by omega,zero_dvd_iff] at hd
    exact (hp z hz).ne' hd
  rw [Nat.le_div_iff_mul_le hg]
  constructor
  · intro h
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    exact h s.gcd hg (fun _ h => Multiset.gcd_dvd h)
  intro h g _ hd
  have hle := Nat.le_of_dvd hg (Multiset.dvd_gcd.mpr hd)
  have h' := (Nat.mul_le_mul_left (2*s.card - 2) hle).trans h
  rwa [Nat.sub_mul,Nat.sub_le_iff_le_add] at h'

theorem Tree.necessary (h : Tree s) : TreeTest s := by
  induction h with
  | pair x hx =>
    refine ⟨by simp,by simp [Positive,hx],⟨x ::ₘ 0,x ::ₘ 0,by simp,rfl⟩,?_⟩
    intro g hg hd
    have hl := Nat.le_of_dvd hx ((divides_cons.mp hd).1)
    simp
    omega
  | @leaf s x y hx hy _ ih =>
    obtain ⟨hn,hp,hb,hr⟩ := ih
    refine ⟨by simp only [card_cons] at hn ⊢;omega,?_,?_,?_⟩
    · simp only [positive_cons] at hp ⊢
      exact ⟨hx, by omega,hp.2⟩
    · obtain ⟨u,v,rfl,he⟩ := hb.pointed
      exact ⟨(x+y) ::ₘ u,x ::ₘ v,by rw [cons_add,add_cons,cons_swap x],
        by simp only [sum_cons];omega⟩
    intro g hg hd
    simp only [divides_cons] at hd
    have h' := hr g hg (divides_cons.mpr ⟨(Nat.dvd_add_right hd.1).mp hd.2.1,hd.2.2⟩)
    simp only [card_cons,sum_cons] at h' ⊢
    linarith [Nat.le_of_dvd hx hd.1]

theorem rich_peel (hx : 0 < x) (h : x < y) (ho : ∀ z ∈ s, x ≤ z)
    (hr : Rich (x ::ₘ y ::ₘ s))
    (hg : 0 < g) (hd : Divides g ((y-x) ::ₘ s)) (hxg : g ∣ x) :
    2*((y-x) ::ₘ s).card*g ≤ ((y-x) ::ₘ s).sum + 2*g := by
  rcases divides_cons.mp hd with ⟨hd',hd''⟩
  specialize hr g hg (divides_cons.mpr ⟨hxg,divides_cons.mpr
    ⟨(Nat.dvd_sub_iff_left h.le hxg).mp hd',hd''⟩⟩)
  simp only [card_cons,sum_cons] at hr ⊢
  by_cases he : g = x
  · subst x
    linarith [Nat.sub_add_cancel h.le]
  have h2 := next_multiple hxg hx he
  have ht := card_mul_le (s:=s) (x:=2*g) (fun z hz => h2.trans (ho z hz))
  linarith

theorem tree_pivot (hn : 3 ≤ s.card) (hp : Positive s) (hb : Balanced s) (hr : Rich s) :
    ∃ x y u v, s = x ::ₘ y ::ₘ (u+v) ∧ x < y ∧ x+u.sum = y+v.sum ∧
      ∀ z ∈ u+v, x ≤ z := by
  obtain ⟨x,D,t,rfl,hx,ht⟩ := ordered (s:=s) (by omega)
  have h : x < D := by
    by_contra! h
    obtain rfl := le_antisymm hx h
    have he := eq_replicate_of_mem (s:=t) (a:=x) (fun z hz => le_antisymm
      (ht z hz).2 (ht z hz).1)
    have hz := hp x (mem_cons_self ..)
    rw [he] at hr
    specialize hr x hz (by simp [Divides,mem_replicate])
    simp at hr
    simp only [card_cons] at hn
    nlinarith [Nat.mul_le_mul_right x hn]
  obtain ⟨u,v,he,hs⟩ := hb.pointed
  have hl : ∀ z ∈ u+v, x ≤ z := by
    rw [← he]
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · exact hx
    exact (ht z hz).1
  by_cases hv : ∃ y ∈ v, x < y
  · obtain ⟨y,hy,hxy⟩ := hv
    obtain ⟨w,rfl⟩ := exists_cons_of_mem hy
    rw [add_cons] at he hl
    rw [sum_cons] at hs
    exact ⟨x,y,u,w,by rw [he],hxy,hs,fun z hz => hl z (mem_cons_of_mem hz)⟩
  have hD : D ∈ u := by
    have hm : D ∈ u+v := by rw [← he]; simp
    exact (mem_add.mp hm).resolve_right (fun him => hv ⟨_,him,h⟩)
  have hv' : v ≠ 0 := by
    intro hw
    rw [hw,sum_zero] at hs
    have := hp x (mem_cons_self ..)
    omega
  obtain ⟨y,hy⟩ := exists_mem_of_ne_zero hv'
  have hxy : x = y := le_antisymm (hl y (mem_add.mpr (.inr hy)))
    (le_of_not_gt (fun he => hv ⟨y,hy,he⟩))
  subst y
  obtain ⟨w,rfl⟩ := exists_cons_of_mem hy
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hD
  rw [cons_add,add_cons] at he hl
  simp only [sum_cons] at hs
  refine ⟨x,D,w,x ::ₘ r,?_,h,?_,?_⟩
  · rw [he,add_cons,add_comm w]
  · rw [sum_cons]
    omega
  rw [add_cons,add_comm w]
  exact fun z hz => hl z (mem_cons_of_mem hz)

theorem split_rich (hx : 0 < x) (h : x < y) (ho : ∀ z ∈ s, x ≤ z)
    (he : x+s.sum = y) : Rich ((y-x) ::ₘ s) := by
  intro g hg hd
  have ht := card_mul_le (s:=s) (x:=g) (fun z hz =>
    Nat.le_of_dvd (hx.trans_le (ho z hz)) ((divides_cons.mp hd).2 z hz))
  rw [card_cons,sum_cons]
  linarith [Nat.sub_add_cancel h.le]

theorem pivot_child (hn : 1 ≤ (u+v).card) (h : x < y) (hx : 0 < x)
    (he : x+u.sum = y+v.sum) (ho : ∀ z ∈ u+v, x ≤ z)
    (hr : Rich ((y-x) ::ₘ (u+v))) :
    TreeTest ((y-x) ::ₘ (u+v)) := by
  refine ⟨by rw [card_cons]; omega,?_,⟨u,(y-x) ::ₘ v,by rw [add_cons],?_⟩,hr⟩
  · exact positive_cons.mpr ⟨by omega,fun z hz => hx.trans_le (ho z hz)⟩
  rw [sum_cons]
  omega

theorem rich_exchange {z : ℕ} (hx : 0 < x) (hy : x < y) (hz : x < z)
    (ho : ∀ t ∈ s, x ≤ t) (hnd : ¬g ∣ x)
    (hd : Divides g ((y-x) ::ₘ z ::ₘ s)) :
    Rich ((z-x) ::ₘ y ::ₘ s) := by
  intro f hf hf'
  simp only [divides_cons] at hf' hd
  have hgf : ¬g ∣ f := fun e => hnd ((Nat.dvd_sub_iff_right hy.le
    (dvd_trans e hf'.2.1)).mp hd.1)
  have ht := card_mul_le (s:=s) (x:=2*f) (fun t ht =>
    next_multiple (hf'.2.2 t ht) (hx.trans_le (ho t ht))
      (fun he => hgf (he.symm ▸ hd.2.2 t ht)))
  have hy' := Nat.le_of_dvd (hx.trans hy) hf'.2.1
  have hz' := Nat.le_of_dvd (show 0 < z-x by omega) hf'.1
  simp only [card_cons,sum_cons]
  linarith

theorem tree_step (hn : 3 ≤ s.card) (hs : TreeTest s) :
    ∃ x y t, s = x ::ₘ y ::ₘ t ∧ 0 < x ∧ x < y ∧ TreeTest ((y-x) ::ₘ t) := by
  obtain ⟨_,hp,hb,hr⟩ := hs
  obtain ⟨x,y,u,v,rfl,h,he,ho⟩ := tree_pivot hn hp hb hr
  have hx := hp x (mem_cons_self ..)
  simp only [card_cons] at hn
  have hk : 1 ≤ (u+v).card := by omega
  by_cases hf : Rich ((y-x) ::ₘ (u+v))
  · exact ⟨x,y,u+v,rfl,hx,h,pivot_child hk h hx he ho hf⟩
  have hv : v ≠ 0 := by
    intro hv
    subst v
    simp only [add_zero,sum_zero] at he ho hf
    exact hf (split_rich hx h ho he)
  unfold Rich at hf
  push Not at hf
  obtain ⟨g,hg,hd,hf⟩ := hf
  have hnd : ¬g ∣ x := fun he => hf.not_ge (rich_peel hx h ho hr hg hd he)
  obtain ⟨z,hz⟩ := exists_mem_of_ne_zero hv
  obtain ⟨v,rfl⟩ := exists_cons_of_mem hz
  rw [add_cons] at hd ho hk ⊢
  have hgz := (divides_cons.mp hd).2
  have hl := ho z (mem_cons_self ..)
  have hz' : x < z := hl.lt_of_ne (fun he => hnd
    (he.symm ▸ hgz z (mem_cons_self ..)))
  have ht : ∀ t ∈ u+v, x ≤ t := fun t ht => ho t (mem_cons_of_mem ht)
  refine ⟨x,z,y ::ₘ (u+v),by rw [cons_swap y],hx,hz',?_⟩
  have ha := rich_exchange hx h hz' ht hnd hd
  rw [← add_cons] at ha ⊢
  apply pivot_child _ hz' hx _ _ ha
  · rw [add_cons,card_cons]
    omega
  · simp only [sum_cons] at he ⊢
    omega
  rw [add_cons]
  intro t h'
  rcases mem_cons.mp h' with rfl | h'
  · exact h.le
  exact ht t h'

theorem tree_of_test {s : Multiset ℕ} (h : TreeTest s) : Tree s := by
  have hn := h.1
  by_cases h2 : s.card = 2
  · obtain ⟨x,t,rfl⟩ := exists_head (s:=s) (by omega)
    obtain ⟨y,rfl⟩ := (card_eq_one (s:=t)).mp (by rw [card_cons] at h2; omega)
    obtain ⟨_,hp,hb,_⟩ := h
    have hx := hp x (mem_cons_self ..)
    have hy := hp y (by simp)
    obtain ⟨u,v,he,hu⟩ := hb.pointed
    have hk := congrArg sum he
    simp only [sum_singleton,sum_add] at hk
    have hl : x = y := by
      by_cases h' : u = 0
      · rw [h',sum_zero] at hu hk
        omega
      have hc := congrArg card he
      simp only [card_singleton,card_add] at hc
      have ht := card_pos.mpr h'
      have hv := card_eq_zero.mp (show v.card = 0 by omega)
      rw [hv,sum_zero] at hu
      omega
    rw [← hl]
    exact Tree.pair x hx
  obtain ⟨x,y,t,rfl,hx,hy,h'⟩ := tree_step (by omega) h
  have ht := Tree.leaf hx (Nat.sub_pos_of_lt hy) (tree_of_test h')
  rwa [Nat.add_sub_of_le hy.le] at ht
termination_by s.card
decreasing_by simp_all only [card_cons]; omega

theorem tree_iff (s : Multiset ℕ) :
    Tree s ↔ 2 ≤ s.card ∧ Positive s ∧ Balanced s ∧ 2*s.card-2 ≤ s.sum / s.gcd := by
  constructor
  · intro h
    obtain ⟨hn,hp,hb,hr⟩ := h.necessary
    exact ⟨hn,hp,hb,(rich_gcd hn hp).mp hr⟩
  rintro ⟨hn,hp,hb,hr⟩
  exact tree_of_test ⟨hn,hp,hb,(rich_gcd hn hp).mpr hr⟩

end SeparableParts
