module

public import OddDiameter.Compare

public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x y b c v w : V} {k : ℕ}

namespace Search

variable {T : Search G x (2*k+1)}

lemma owner_ne (hb : T.level b = k) (hl : k+1 ≤ T.level c) : T.owner c ≠ b := by
  intro e
  have := owner_level hl
  rw [e] at this
  omega

lemma count_full (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hs : ¬ HasRun G (k+1))
    (hb : T.level b = k) : (T.free b).card ≤ fullCount G k b := by
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨T.subtree b ((mem_free.mp hv).1), free_full h hs hk hb hv⟩

lemma reserve_group (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hw : T.Reserve w) (hl : k+1 ≤ T.level w)
    (hsmall : T.groupNet w (T.owner w) < 2) :
    ∃ u, T.owner u = T.owner w ∧ T.level u = 2*k+1 := by
  let S := T.group (T.owner w)
  have hmem : w ∈ S := mem_group.mpr rfl
  obtain ⟨u, hu, hmax⟩ := exists_max_image S T.level ⟨w, hmem⟩
  have he := mem_group.mp hu
  have hl' := hmax w hmem
  by_cases hn : T.level u = 2*k+1
  · exact ⟨u, he, hn⟩
  have hu' : T.children u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hm : v ∈ S := mem_group.mpr ((owner_child (by omega) hv).trans he)
    have := hmax v hm
    have := next_level hv
    omega
  have hu'' := T.slots u
  rw [hu', card_empty, Nat.add_zero] at hu''
  have hs : 1 ≤ 2*k+1 - T.level u := by have := T.bound u; omega
  by_cases hne : u = w
  · subst u
    have h₀ := net_le (w := w) (T := T) (v := w) rfl
    have hm := hw.branch
    unfold Branch at hm
    have h₁ := Nat.mul_le_mul_left (T.level w - (k+1))
      (show 1 ≤ load G w by unfold load; omega)
    have h₂ := Nat.mul_le_mul_left (2*k+1 - T.level w)
      (show 2 ≤ T.unused w by omega)
    rw [Nat.mul_one] at h₁
    simp only [net, charge, ite_true] at h₀
    omega
  · have ht : ({u,w} : Finset V) ⊆ S := insert_subset hu (singleton_subset_iff.mpr hmem)
    have h₀ := sum_le_sum_of_subset_of_nonneg (f := T.net w) ht
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hne), sum_singleton] at h₀
    change T.net w u + T.net w w ≤ T.groupNet w (T.owner w) at h₀
    have hp := Nat.mul_le_mul_left (2*k+1 - T.level u) (h.positive u)
    rw [Nat.mul_one, ← hu''] at hp
    have hn' : 1 ≤ T.net w u := by simp only [net, charge, hne, ite_false]; omega
    have hm : 1 ≤ T.net w w := by simp only [net, ite_true]; have := hw.large; omega
    omega

lemma second_terminal (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hr : Run G x b k) (hs : ¬ HasRun G (k+1)) (hw : T.Reserve w)
    (ha : (∑ v, T.groupNet w v) < (G b).card) :
    ∃ v c, Run G v c k ∧ c ≠ b ∧ ∃ a, Full G k a ∧ v ∈ G a := by
  have hb := T.terminal_depth hr (hr.ends h.enlarge hs)
  have hf := free_count hw hk hb ha
  by_cases hh : 2 ≤ (T.free b).card
  · exact other_terminal h hr hs hk hh
  have he : w ≠ b := by intro e; subst w; simp at hf; omega
  have hl := T.later hr hw.branch he
  have hne := owner_ne hb hl
  have hs' := group_bound hw hk hb ha hne
  obtain ⟨u, hu, hu'⟩ := reserve_group hk h hw hl (by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (T.free b).card by omega)
  have hn : T.owner u ≠ y := by
    rw [hu]
    intro e
    have hx := (mem_free.mp hy).2
    have ht := cost_le e
    have := hw.large
    omega
  exact other_terminal_outside h hr hs hk hy hn hu'

end Search

omit [Fintype V] in
lemma full_zero (hk : 2 ≤ k) (hw : Full G k w) : fullCount G k w = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨he, hf⟩ := mem_filter.mp hv
  exact hf.separate hk he hw

lemma new_terminal (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hbad : k * excess G + k+2 < Fintype.card V)
    (hs : ¬ HasRun G (k+1)) (hb : Run G x b k) :
    ∃ v c, Run G v c k ∧ c ≠ b ∧ ∃ a, Full G k a ∧ v ∈ G a := by
  obtain ⟨T⟩ := search_exists h.close x
  obtain ⟨w, hw⟩ := Search.reserve_exists h hb hs T
  have ha := Search.credit hw hk (search_shortfall h hb hs T hbad)
  exact Search.second_terminal hk h hb hs hw ha

theorem terminal_comparison (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hbad : k * excess G + k+2 < Fintype.card V)
    (hs : ¬ HasRun G (k+1)) (hb : Run G x b k) (hc : Run G y c k) (he : c ≠ b)
    (hwf : Full G k w) (hxe : x ∈ G w) :
    fullCount G k c + (if c ∉ G b ∨ b ∈ G c then 1 else 0) ≤ fullCount G k b := by
  obtain ⟨T⟩ := search_exists h.close x
  have hw : T.Reserve w := ⟨hxe, hwf.1⟩
  have ha := Search.credit hw hk (search_shortfall h hb hs T hbad)
  have hbb := hb.ends h.enlarge hs
  have hcc := hc.ends h.enlarge hs
  have ht := T.terminal_depth hb hbb
  have hl := T.later hb hcc he
  have hf := Search.free_count hw hk ht ha
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (T.free b).card by omega)
  by_cases hh : c = w
  · subst c
    have := Search.count_full hk h hs ht
    rw [full_zero hk hwf]
    split <;> omega
  have hn := (Search.free_full h hs hk ht hz).separate hk (T.subtree b (Search.mem_free.mp hz).1)
  have hfull := fewer_full h hc hbb he hn
  have hu := (Search.compare_cost hk hw hh hcc hl ht (hb.first_nonbranch hk) hn hfull).trans
    ((Search.group_bound hw hk ht ha (Search.owner_ne ht hl)).trans
      (Search.count_full hk h hs ht))
  have hx : T.level c = k+1 → c ∈ G b := by
    intro hd
    have hr := hb.remainder (T.found c) (by omega)
    rw [show T.level c - k = 0+1 by omega] at hr
    obtain ⟨u, hu, hs⟩ := hr.first
    rwa [← hs.zero]
  split <;> split at hu <;> first | omega | (exfalso; grind)

theorem long_run (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hm : 2*k+1 < Fintype.card V) (hr : HasRun G k) :
    Fintype.card V ≤ k * excess G + k+2 := by
  by_contra! hbad
  have hs : ¬ HasRun G (k+1) := fun hr => (not_lt.mpr (longer h hm hr)) hbad
  obtain ⟨x, b, hb⟩ := hr
  obtain ⟨y, c, hc, _, u, hu, hy⟩ := new_terminal hk h hbad hs hb
  obtain ⟨z, d, hd, he, v, hv, hz⟩ := new_terminal hk h hbad hs hc
  have h₁ := terminal_comparison hk h hbad hs hc hd he hu hy
  have h₂ := terminal_comparison hk h hbad hs hd hc he.symm hv hz
  split at h₁ <;> split at h₂ <;> first | omega | tauto

theorem either_run (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hm : 2*k+1 < Fintype.card V) (hr : HasRun G k ∨ HasRun (rev G) k) :
    Fintype.card V ≤ k * excess G + k+2 := by
  rcases hr with hr|hr
  · exact long_run hk h hm hr
  · simpa only [rev_excess h.enlarge] using long_run hk h.reverse hm hr

end OddDiameter
