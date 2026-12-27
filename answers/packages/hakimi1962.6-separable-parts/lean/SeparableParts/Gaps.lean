module

public import SeparableParts.Connected

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {l u b x y m D : ℕ}

theorem Profile.skip (hl : Profile x y l) (hu : Profile x y u) (ha : l ≤ b)
    (hb : b+1 ≤ u) : Profile x y b ∨ Profile x y (b+1) := by
  rcases hl with ⟨p,i,j,hp,hx,hy,he⟩ | ⟨i,j,hx,hy,he⟩
  · let k := (b+1-l)/2
    have hk : i+k+(j+k)+1=b ∨ i+k+(j+k)+1=b+1 := by unfold k;omega
    by_cases ht : 2 ≤ p-2*k
    · rcases hk with hk | hk
      · exact .inl (.inl ⟨p-2*k,i+k,j+k,ht,by omega,by omega,hk.symm⟩)
      exact .inr (.inl ⟨p-2*k,i+k,j+k,ht,by omega,by omega,hk.symm⟩)
    rcases hu with ⟨q,a,c,hq,hx',hy',hu'⟩ | ⟨a,c,hx',hy',hu'⟩
    · omega
    exact .inr (.inr ⟨a,c,hx',hy',by omega⟩)
  exact .inl (.inr ⟨i,j,hx,hy,by omega⟩)

theorem TwoMarked.skip (ht : TwoMarked s) (hl : Parts l 1 s) (hu : Parts u 1 s)
    (ha : l ≤ b) (hb : b+1 ≤ u) : Parts b 1 s ∨ Parts (b+1) 1 s := by
  obtain ⟨x,y,t,rfl,hx,hy,hm⟩ := ht
  rw [eq_replicate_of_mem hm] at hl hu ⊢
  have hlo := (two_hubs hx hy _ _).mp hl
  have hhi := (two_hubs hx hy _ _).mp hu
  rcases hlo.2.skip hhi.2 ha hb with h | h
  · exact .inl (profile_parts hx hy h (by omega))
  exact .inr (profile_parts hx hy h (by omega))

theorem Window.shift (h : Window s b) (hn : b+4 ≤ s.card) : Window s (b+1) := by
  refine ⟨h.positive,h.even,by omega,h.size,h.leaves.trans (by omega),?_⟩
  intro z hz
  have := h.roots z hz
  omega

theorem window_of_lower (hl : Parts l 1 s) (hb : l ≤ b) (hn : b+3 ≤ s.card)
    (hs : 2*s.card ≤ s.sum) : Window s b := by
  have he := hl.eligible (by omega) hs
  refine ⟨he.positive,he.even,hn,hs,he.leaves.trans hb,?_⟩
  intro z hz
  have := he.roots z hz
  omega

theorem Window.no_mark (h : Window s b) (ht : ¬TwoMarked s) (hl : 1 ∉ s) :
    3 ≤ high s := by
  have := h.rank
  by_contra! hw
  apply ht
  apply two_marked (by omega) _ (by omega)
  intro z hz
  have := h.positive z hz
  have : z ≠ 1 := fun he => hl (he ▸ hz)
  omega

theorem Window.all_even (h : Window s b) (ht : ¬TwoMarked s) (he : Divides 2 s)
    (hb : 2*(s.card+b) ≤ s.sum+2) (hn : 2*(s.card+b) ≠ s.sum) : Parts b 1 s := by
  have hh := h.no_mark ht (fun h => by have := he _ h;omega)
  obtain ⟨z,hz,h3⟩ := high_pos (s:=s) (by omega)
  have := he z hz
  exact eligible_parts (h.large hh ⟨z,hz,by omega⟩ (fun _ => ⟨hb,hn⟩))

theorem Window.low_skip (h : Window s b) (ht : ¬TwoMarked s) (hn : b+4 ≤ s.card)
    (hb : 2 ≤ b) (hu : Divides 2 s → 2*(s.card+(b+1)) ≤ s.sum+2) :
    Parts b 1 s ∨ Parts (b+1) 1 s := by
  have h' := h.shift hn
  by_cases hl : 1 ∈ s
  · by_cases hb3 : b=3
    · exact .inr (eligible_parts (h'.leaf hl (by omega)))
    exact .inl (eligible_parts (h.leaf hl (by omega)))
  by_cases he : Divides 2 s
  · have := hu he
    by_cases hh : 2*(s.card+b) = s.sum
    · exact .inr (h'.all_even ht he (by omega) (by omega))
    exact .inl (h.all_even ht he (by omega) hh)
  have hh := h.no_mark ht hl
  by_cases hm : ∃ z ∈ s, 4 ≤ z
  · exact .inl (eligible_parts (h.large hh hm (fun hd => (he hd).elim)))
  push Not at hm
  have hm' : ∀ z ∈ s, z=2 ∨ z=3 := by
    intro z hz
    have := hm z hz
    have := h.positive z hz
    have : z ≠ 1 := fun he => hl (he ▸ hz)
    omega
  by_cases h2 : 2 ∈ s
  · obtain ⟨z,hz,h3⟩ := high_pos (s:=s) (by omega)
    have ht' : 3 ∈ s := by rwa [← show z=3 by have := hm z hz;omega]
    by_cases hb2 : b=2
    · exact .inr (eligible_parts (h'.twos_threes hh h2 ht' (by omega)))
    exact .inl (eligible_parts (h.twos_threes hh h2 ht' hb2))
  have hc : ∀ z ∈ s, z=3 := fun z hz =>
    (hm' z hz).resolve_left (fun he => h2 (he ▸ hz))
  have hq := eq_replicate_of_mem hc
  have heven := h.even
  rw [hq] at heven ⊢
  simp at heven
  by_cases hb' : b=2 ∨ b=4
  · exact .inr (constant_connected (by decide) heven (by omega) (by omega) (by omega))
  exact .inl (constant_connected (by decide) heven hb (by omega) (by omega))

theorem Window.high_nonconstant (h : Window s b) (ha : ∀ z ∈ s, 3 ≤ z)
    (ht : Tree s) : Parts b 1 s := by
  have hn := h.rank
  have hh := high_eq ha
  have hm : ∃ z ∈ s, 4 ≤ z := by
    by_contra! hm
    have hu : ∀ z ∈ s, z=3 := fun z hz => by have := hm z hz;have := ha z hz;omega
    have hd : Divides 3 s := fun z hz => by rw [hu z hz]
    have hs := congrArg sum (eq_replicate_of_mem hu)
    simp at hs
    have := ht.necessary.2.2.2 3 (by decide) hd
    omega
  apply eligible_parts
  apply h.large (by omega) hm
  intro hd
  have he := card_mul_le (s:=s) (x:=4) (fun z hz =>
    by have := ha z hz;have := hd z hz;omega)
  omega

theorem Window.high_skip (d : Degrees s m D) (h : Window s b) (ht : ¬TwoMarked s)
    (hn : b+3 = s.card) (hu : Tree s) : Parts b 1 s ∨ Parts (b+1) 1 s := by
  have hh := h.roots D d.top
  have hd : D < m := by have := d.total;omega
  have hs := hu.scaled_bound
  by_cases he : s.sum/s.gcd = 2*s.card-2
  · have hg := d.gcd_pos
    have hm := h.size
    have hc : Divides s.gcd s := fun _ hz => Multiset.gcd_dvd hz
    by_cases h3 : 3 ≤ s.gcd
    · left
      exact h.high_nonconstant (fun z hz =>
        h3.trans (Nat.le_of_dvd (d.positive z hz) (hc z hz))) hu
    have h2 : s.gcd = 2 := by
      by_contra! hf
      rw [show s.gcd=1 by omega,Nat.div_one] at he
      omega
    rw [h2] at hc he
    exact .inl (h.all_even ht hc (by omega) (by omega))
  by_cases hf : Blocked s
  · obtain ⟨a,p,i,j,ha,hp,hi,hj,rfl⟩ := hf
    have hl := h.leaves
    simp only [card_cons,card_replicate] at hn
    have ha' : 3 ≤ a := by
      by_contra! hw
      rcases (show a=1 ∨ a=2 by omega) with rfl | rfl
      · rw [count_cons,count_cons,count_replicate_self] at hl
        omega
      exact ht ⟨_,_,_,rfl,by omega,by omega,by simp [Twos,mem_replicate]⟩
    have := larger_hub a hp hi
    have := larger_hub a hp hj
    exact .inl (h.high_nonconstant (by simp [mem_replicate];omega) hu)
  right
  have hh' := (connected_near_iff d).mpr ⟨hd,by omega,he,hf⟩
  rwa [show s.card-2 = b+1 by omega] at hh'

theorem gap_bound (d : Degrees s m D) (hl : Parts l 1 s) (hu : Parts u 1 s)
    (ha : l ≤ b) (hb : b+1 ≤ u) : Parts b 1 s ∨ Parts (b+1) 1 s := by
  rcases ha.eq_or_lt with rfl | ha
  · exact .inl hl
  rcases hb.eq_or_lt with rfl | hb
  · exact .inr hu
  by_cases ht : TwoMarked s
  · exact ht.skip hl hu ha.le hb.le
  have hn := hu.rank
  have hs : 2*s.card ≤ s.sum := by
    have := hl.forest_bound
    have := hl.even
    omega
  have hw := window_of_lower hl ha.le (by omega : b+3 ≤ s.card) hs
  by_cases h : b+3 = s.card
  · exact hw.high_skip d ht h (hu.tree rfl (by omega))
  have := (hl.connected_leaves rfl).2.2 hs
  exact hw.low_skip ht (by omega) (by omega) (fun hd => by have := (hu.parity hd).2;omega)

end SeparableParts
