module

public import OddDiameter.Reserve

public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x y b c v w : V} {k : ℕ}

omit [Fintype V] in
lemma Run.first_nonbranch (hk : 2 ≤ k) (hr : Run G x b k) : ¬ Branch G x := by
  have := hr.before (.stop x) (by omega)
  unfold Branch
  omega

omit [Fintype V] in
lemma Full.separate (hk : 2 ≤ k) (hy : Full G k y) (he : y ∈ G b) : ¬ Full G k b := by
  intro hf
  obtain ⟨u, hu⟩ := hf.2 _ he
  exact hu.first_nonbranch hk hy.1

omit [Fintype V] in
lemma run_distance {t : ℕ} (hr : Run G x b k) (hv : Branch G v)
    (hw : Walk G x v t) : k ≤ t := by
  by_contra! ht
  have := hr.before hw ht
  unfold Branch at hv
  omega

omit [Fintype V] in
lemma full_distance {t : ℕ} (hf : Full G k y) (hv : Branch G v)
    (hne : y ≠ v) (hw : Walk G y v t) : k + 1 ≤ t := by
  cases t with
  | zero => exact False.elim (hne hw.zero)
  | succ t =>
    obtain ⟨u, hu, hs⟩ := hw.first
    obtain ⟨a, ha⟩ := hf.2 _ hu
    have := run_distance ha hv hs
    omega

lemma fewer_full (h : Budget G (2*k+1)) (hc : Run G y c k)
    (hb : Branch G b) (he : c ≠ b) (hn : ¬ Full G k b) :
    fullCount G k c < (G c).card := by
  obtain ⟨t, ht, hw⟩ := h.close y b
  have hs := run_distance hc hb hw
  have ha := hc.remainder hw hs
  cases hd : t - k with
  | zero =>
    rw [hd] at ha
    exact False.elim (he ha.zero)
  | succ d =>
    rw [hd] at ha
    obtain ⟨u, hu, hr⟩ := ha.first
    have hnf : ¬ Full G k u := by
      intro hf
      have hne : u ≠ b := by intro e; subst u; exact hn hf
      have := full_distance hf hb hne hr
      omega
    exact card_lt_card ⟨filter_subset _ _, fun h => hnf (mem_filter.mp (h hu)).2⟩

namespace Search

variable {T : Search G x (2*k+1)}

lemma net_branch (hw : T.Reserve w) (hk : 2 ≤ k) (hc : Branch G c)
    (hl : k+1 < T.level c) : 1 ≤ T.net w c := by
  unfold net
  split
  · next he =>
      subst c
      have := hw.large
      omega
  · unfold charge
    have := Nat.mul_pos (Nat.sub_pos_of_lt hl)
      (show 0 < load G c by unfold Branch at hc; unfold load; omega)
    omega

lemma missing {S : Finset V} (hs : S ⊆ G c \ T.children c)
    (he : v ∈ G c) (hn : v ∉ T.children c) (hm : v ∉ S) :
    S.card + 1 ≤ T.unused c := by
  have ht := card_le_card (insert_subset (mem_sdiff.mpr ⟨he, hn⟩) hs)
  rwa [card_insert_of_notMem hm] at ht

lemma net_slots (hw : T.Reserve w) (hc : Branch G c) (hl : T.level c < 2*k+1)
    (hb : T.level b = k) (ha : k+1 ≤ T.level c) {S : Finset V}
    (hs : S ⊆ G c \ T.children c) (hx : x ∉ S) (hn : b ∉ S) :
    S.card + (if k+1 < T.level c ∨ b ∈ G c then 1 else 0) ≤ T.net w c := by
  have hr : 1 ≤ load G c := by unfold Branch at hc; unfold load; omega
  have h₁ := Nat.mul_le_mul_left (T.level c - (k+1)) hr
  rw [Nat.mul_one] at h₁
  have hp : 1 ≤ 2*k+1 - T.level c := by omega
  unfold net charge
  by_cases hcw : c = w
  · subst c
    have hu := missing hs hw.edge (fun h => (child.mp h).1 rfl) hx
    have h₂ := Nat.mul_le_mul_left (2*k+1 - T.level w) hu
    rw [Nat.mul_add, Nat.mul_one] at h₂
    have h₃ := Nat.mul_le_mul_right S.card hp
    rw [one_mul] at h₃
    simp only [ite_true]
    split <;> omega
  · have h₂ := Nat.mul_le_mul_right (T.unused c) hp
    rw [one_mul] at h₂
    have hu : S.card ≤ T.unused c := card_le_card hs
    simp only [hcw, ite_false]
    split
    · next h =>
        rcases h with h|h
        · omega
        · have hj := missing hs h (fun hh => by have := next_level hh; omega) hn
          omega
    · omega

lemma compare_cost (hk : 2 ≤ k) (hw : T.Reserve w) (he : c ≠ w) (hc : Branch G c)
    (hl : k+1 ≤ T.level c) (hb : T.level b = k)
    (hx : ¬ Branch G x) (hn : ¬ Full G k b) (hf : fullCount G k c < (G c).card) :
    fullCount G k c + (if k+1 < T.level c ∨ b ∈ G c then 1 else 0) ≤
      T.groupNet w (T.owner c) := by
  let R := (G c).filter (Full G k)
  by_cases hh : 2*k+1 ≤ T.level c
  · apply le_trans _ (net_le (T := T) (v := c) rfl)
    have hd := Nat.mul_le_mul_right (load G c)
      (show 2 ≤ T.level c - (k+1) by omega)
    simp only [net, he, ite_false, charge, load]
    unfold load at hd
    unfold Branch at hc
    split <;> omega
  let S := R ∩ T.children c
  have hs : S.card ≤ ∑ v ∈ S, T.net w v := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hm, he⟩ := mem_inter.mp hv
    have hv' := next_level he
    exact net_branch hw hk (mem_filter.mp hm).2.1 (by omega)
  have hne : c ∉ S := by
    intro h
    have := next_level (mem_inter.mp h).2
    omega
  have ht : insert c S ⊆ T.group (T.owner c) := by
    intro v hv
    rcases mem_insert.mp hv with he|he
    · subst v; exact mem_group.mpr rfl
    · exact mem_group.mpr (owner_child hl (mem_inter.mp he).2)
  have hsum := sum_le_sum_of_subset_of_nonneg (f := T.net w) ht
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hne] at hsum
  have hs' : R \ T.children c ⊆ G c \ T.children c := by
    intro v hv
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩
  have hu := net_slots hw hc (by omega) hb hl hs'
    (fun h => hx (mem_filter.mp (mem_sdiff.mp h).1).2.1)
    (fun h => hn (mem_filter.mp (mem_sdiff.mp h).1).2)
  have ho : S.card + (R \ T.children c).card = R.card := card_inter_add_card_sdiff _ _
  change R.card + _ ≤ _
  unfold groupNet
  omega

end Search

end OddDiameter
