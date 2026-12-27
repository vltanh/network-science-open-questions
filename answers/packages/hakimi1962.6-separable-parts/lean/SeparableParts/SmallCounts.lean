module

public import SeparableParts.NearRank

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {x y m D k q n b : ℕ}

theorem close_block (hn : 3 ≤ s.card) (hx : 2 ≤ x)
    (h : ∀ z ∈ s, x ≤ z ∧ z ≤ x+1) (he : 2 ∣ s.sum) : Block s := by
  refine ⟨by omega,fun z hz => by have := h z hz; omega,he,
    fun _ z hz => hx.trans (h z hz).1,?_⟩
  intro z hz
  have hz' := h z hz
  obtain ⟨t,rfl⟩ := exists_cons_of_mem hz
  have hl := card_mul_le (s:=t) (x:=x) (fun v hv => (h v (mem_cons_of_mem hv)).1)
  rw [card_cons] at hn ⊢
  rw [sum_cons] at he ⊢
  have hh : x+2*t.card ≤ t.card*x+2 := by nlinarith
  omega

theorem duplicate (hn : 3 ≤ s.card) (h : ∀ z ∈ s, x ≤ z ∧ z ≤ x+1) :
    ∃ z t, s = z ::ₘ z ::ₘ t := by
  obtain ⟨a,t,rfl⟩ := exists_head (s:=s) (by omega)
  rw [card_cons] at hn
  obtain ⟨b,u,rfl⟩ := exists_head (s:=t) (by omega)
  rw [card_cons] at hn
  obtain ⟨c,v,rfl⟩ := exists_head (s:=u) (by omega)
  simp only [mem_cons] at h
  have ha := h a (by simp)
  have hb := h b (by simp)
  have hc := h c (by simp)
  rcases (show a=b ∨ a=c ∨ b=c by omega) with rfl | rfl | rfl
  · exact ⟨_,_,rfl⟩
  · exact ⟨a,b ::ₘ v,by rw [cons_swap b a]⟩
  exact ⟨b,a ::ₘ v,by simp only [cons_swap]⟩

theorem two_close (hn : 5 ≤ s.card) (hx : 2 ≤ x)
    (h : ∀ z ∈ s, x ≤ z ∧ z ≤ x+1) (he : 2 ∣ s.sum) : Attains s 2 := by
  obtain ⟨y,t,rfl⟩ := duplicate (by omega) h
  simp only [card_cons] at hn
  simp only [sum_cons] at he
  have ht := close_block (s:=t) (by omega) hx
    (fun z hz => h z (by simp [hz])) (by omega)
  have := h y (mem_cons_self ..)
  have hr := Parts.isolated (bundle (x:=y) (by omega)) ht.single
  rw [cons_add,cons_add,zero_add] at hr
  exact ⟨_,hr⟩

theorem lower_tight (h : ∀ z ∈ s, x ≤ z) (hs : s.sum = s.card*x) :
    ∀ z ∈ s, z = x := by
  intro z hz
  have := h z hz
  obtain ⟨u,rfl⟩ := exists_cons_of_mem hz
  have ht := card_mul_le (s:=u) (x:=x) (fun t ht => h t (mem_cons_of_mem ht))
  rw [card_cons,sum_cons] at hs
  linarith

theorem two_largest (hx : 2 ≤ x) (hn : 2 ≤ t.card)
    (hD : 0 < D) (ho : ∀ z ∈ t, x ≤ z) (hs : t.sum = t.card*x)
    (he : 2 ∣ (x ::ₘ D ::ₘ D ::ₘ t).sum) :
    Attains (x ::ₘ D ::ₘ D ::ₘ t) 2 := by
  have ht : ∀ z ∈ x ::ₘ t, x ≤ z ∧ z ≤ x+1 := by
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    rw [lower_tight ho hs z hz]
    omega
  simp only [sum_cons] at he
  have hb := close_block (by rw [card_cons];omega) hx ht (by rw [sum_cons]; omega)
  have h := Parts.isolated (bundle hD) hb.single
  rw [cons_add,cons_add,zero_add] at h
  refine ⟨2,?_⟩
  simpa only [cons_swap] using h

theorem cycles (hb : 1 ≤ b) (hs : 2*b ≤ n) : Attains (replicate n 2) b := by
  have hw := many_pairs (g:=2) (by decide) (b-1)
  have hh := Parts.isolated (all_twos (n:=n-2*(b-1)) (by omega)) hw
  rw [← replicate_add,Nat.sub_add_cancel (by omega : 2*(b-1) ≤ n), Nat.sub_add_cancel hb] at hh
  exact ⟨_,hh⟩

theorem peeled_tie {z : ℕ} (hx : 2 ≤ x) (hn : 2 ≤ t.card)
    (h : z ≤ D) (hD : x < D) (ho : ∀ y ∈ t, x ≤ y)
    (hs : x+(D+(z+t.sum)) = 2*m) (hz : m < t.card+x+z)
    (he : 2 ∣ (x ::ₘ D ::ₘ z ::ₘ t).sum) :
    Attains (x ::ₘ D ::ₘ z ::ₘ t) 2 := by
  have hh := card_mul_le ho
  have ht : 2*t.card+x ≤ t.card*x+2 := by nlinarith
  have hD' : z = D := by omega
  subst z
  exact two_largest hx hn (by omega) ho (by omega) he

theorem peeled_lower {z : ℕ} (d : Degrees (x ::ₘ D ::ₘ t) m D)
    (e : Degrees ((D-x) ::ₘ t) (m-x) z) (hx : 2 ≤ x) (hn : 3 ≤ t.card)
    (hD : x < D) (ho : ∀ y ∈ t, x ≤ y ∧ y ≤ D)
    (hb : 2 ≤ b) (hl : leastCount (x ::ₘ D ::ₘ t) m D < b) :
    leastCount ((D-x) ::ₘ t) (m-x) z ≤ b-1 ∨ Attains (x ::ₘ D ::ₘ t) b := by
  have hm := d.bound
  have hleaves : t.count 1 = 0 := count_eq_zero.mpr (fun h =>
    by have := ho 1 h;omega)
  have hf : LeafBound ((D-x) ::ₘ t) ≤ b-1 ∨ Attains (x ::ₘ D ::ₘ t) b := by
    by_cases he : b = 2 ∧ D = x+1
    · obtain ⟨rfl,he⟩ := he
      right
      apply two_close (by simp only [card_cons];omega) hx _ d.even
      intro w hw
      simp only [mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · omega
      · omega
      have := ho w hw
      omega
    left
    unfold LeafBound
    rw [count_cons,hleaves]
    split_ifs <;> omega
  rcases hf with hf | hf
  · have hh := e.top
    have hmax : ((D-x) ::ₘ t).card + z - (m-x+1) ≤ b-1 ∨ Attains (x ::ₘ D ::ₘ t) b := by
      unfold leastCount at hl
      simp only [card_cons] at hl ⊢
      rcases mem_cons.mp hh with rfl | hz
      · left
        omega
      have hz' := (ho z hz).2
      obtain ⟨u,rfl⟩ := exists_cons_of_mem hz
      have ho' : ∀ y ∈ u, x ≤ y := fun y hy => (ho y (mem_cons_of_mem hy)).1
      have hs := d.total
      simp only [sum_cons] at hs
      simp only [card_cons] at hn ⊢
      have hbound := card_mul_le ho'
      have ht : 2*u.card+x ≤ u.card*x+2 := by nlinarith
      by_cases h : m < u.card+x+z
      · have he : b = 2 ∨ ((u.card+1+1)+z-(m-x+1) ≤ b-1) := by omega
        rcases he with rfl | h'
        · exact .inr (peeled_tie hx (by omega) hz' hD ho' hs h d.even)
        exact .inl h'
      left
      omega
    unfold leastCount
    exact hmax.imp_left fun h => max_le h hf
  exact .inr hf

end SeparableParts
