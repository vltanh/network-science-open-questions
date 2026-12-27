module

public import SeparableParts.Budget

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {x y a p i j : ℕ}

theorem larger_hub (a : ℕ) (hp : 0 < p) (hi : 0 < i) : a < p+i*a := by
  nlinarith

theorem blocked_minimum (h : Blocked s) :
    ∃ a t, s = a ::ₘ a ::ₘ t ∧ ∀ z ∈ t, a ≤ z := by
  obtain ⟨a,p,i,j,_,hp,hi,hj,rfl⟩ := h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i+j by omega)
  rw [show i+j = k+1+1 by omega, replicate_succ, replicate_succ]
  refine ⟨a,(p+i*a) ::ₘ (p+j*a) ::ₘ replicate k a,?_,?_⟩
  · simp [cons_swap]
  · simp [larger_hub a hp hi |>.le, larger_hub a hp hj |>.le, mem_replicate]

theorem free_minimum (h : ∀ z ∈ s, x < z) : ¬ Blocked (x ::ₘ s) := by
  intro hb
  obtain ⟨a,t,he,ht⟩ := blocked_minimum hb
  rcases cons_eq_cons.mp he with ⟨rfl,rfl⟩ | ⟨hne,u,rfl,h'⟩
  · exact (h _ (mem_cons_self ..)).false
  · have hxt : x ∈ a ::ₘ t := by rw [h']; exact mem_cons_self ..
    have ha := h _ (mem_cons_self ..)
    exact ha.not_ge (ht _ ((mem_cons.mp hxt).resolve_left hne))

theorem hubs_cannot_both_remain (ha : 0 < a) (hi : 0 < i)
    (h : Budget (y ::ₘ replicate (i+j) a)) (he : x + y = p+j*a) (hx : x = p+i*a) :
    False := by
  have hd : a ∣ y := by
    rw [show y = j*a - i*a by omega]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  specialize h a ha (by simp [hd, Divides, mem_replicate])
  simp [Room] at h
  nlinarith [h.1, Nat.mul_le_mul_right a hi]

theorem cut_hub (ha : 0 < a) (hp : 0 < p) (hi : 0 < i) (hj : 0 < j)
    (he : a+y = p+i*a) {k : ℕ} (hk : i+j = k+1)
    (hs : Strict (y ::ₘ (p+j*a) ::ₘ replicate k a))
    (hb : ¬Blocked (y ::ₘ (p+j*a) ::ₘ replicate k a)) : False := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hi
  have hki : k = u+j := by omega
  have hy : y = p+u*a := by rw [hu] at he; nlinarith
  by_cases h : u = 0
  · subst u
    have hm := (hs (p+j*a) (by simp)).2
    simp [hy,hki] at hm
    omega
  exact hb ⟨a,p,u,j,ha,hp,by omega,hj,by rw [hki,hy]⟩

theorem cut_parent (ha : 0 < a) (hp : 0 < p) (hi : 0 < i) (hj : 0 < j)
    (he : x+y = p+i*a) (hw : x ::ₘ s = (p+j*a) ::ₘ replicate (i+j) a)
    (hs : Strict (y ::ₘ s)) (hr : Budget (y ::ₘ s)) (hb : ¬Blocked (y ::ₘ s)) :
    False := by
  have hx : x ∈ (p+j*a) ::ₘ replicate (i+j) a := by rw [← hw]; simp
  simp only [mem_cons, mem_replicate] at hx
  rcases hx with h | ⟨_,rfl⟩
  · rw [h] at hw
    rw [(cons_inj_right _).mp hw, Nat.add_comm i] at hr
    exact hubs_cannot_both_remain ha hj hr he h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i+j by omega)
  have hk' : i+j = k+1 := by omega
  rw [hk', replicate_succ, cons_swap (p+j*x)] at hw
  rw [(cons_inj_right _).mp hw] at hs hb
  exact cut_hub ha hp hi hj he hk' hs hb

theorem leaf_free (hy : 0 < y) (hs : Strict (y ::ₘ s))
    (hr : Budget (y ::ₘ s)) (hb : ¬Blocked (y ::ₘ s)) :
    ¬Blocked (x ::ₘ (x+y) ::ₘ s) := by
  rintro ⟨a,p,i,j,ha,hp,hi,hj,he⟩
  have hx : x ∈ (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a := by rw [← he]; simp
  have hP : x+y ∈ (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a := by rw [← he]; simp
  simp only [mem_cons, mem_replicate] at hx hP
  rw [cons_swap x] at he
  rcases hP with h | h | ⟨_,h⟩
  · rw [h] at he
    exact cut_parent ha hp hi hj h ((cons_inj_right _).mp he) hs hr hb
  · rw [h, cons_swap (p+i*a), Nat.add_comm i j] at he
    exact cut_parent ha hp hj hi h ((cons_inj_right _).mp he) hs hr hb
  have := larger_hub a hp hi
  have := larger_hub a hp hj
  omega

theorem Triangle.necessary (h : Triangle s) : Test s := by
  induction h with
  | core a b c ha hb hc =>
    refine ⟨by simp,?_,?_,core_budget a b c ha hb hc,?_⟩
    · exact ⟨a+b+c,by simp; omega⟩
    · simp [Strict]
      omega
    · rintro ⟨a,p,i,j,_,_,hi,hj,he⟩
      have hcard := congrArg card he
      simp at hcard
      omega
  | @leaf s x y hx hy _ ih =>
    obtain ⟨hn,h2,hs,hr,hb⟩ := ih
    refine ⟨by simp only [card_cons] at hn ⊢; omega,?_,?_,leaf_budget hx hr,leaf_free hy hs hr hb⟩
    · obtain ⟨m,hm⟩ := h2
      exact ⟨m+x,by simp only [sum_cons] at hm ⊢; omega⟩
    · intro z hz
      have ht := hs y (mem_cons_self ..)
      simp only [sum_cons] at ht ⊢
      rcases mem_cons.mp hz with rfl | h'
      · omega
      · rcases mem_cons.mp h' with rfl | h'
        · omega
        have hz' := hs z (mem_cons_of_mem h')
        simp only [sum_cons] at hz'
        omega

end SeparableParts
