module

public import DimerLimit.LadderBalancedLower

public section

open Finset

namespace DimerLimit.Ladder

variable {H h i j x : ℕ} {s : Bool} {S T : Finset ℕ}

theorem trim (sub : S ⊆ block h) (le : i ≤ h) : #S ≤ #(S ∩ block i) + 2 * (h-i) := by
  have w : S ⊆ (S ∩ block i) ∪ (block h \ block i) := by
    intro x hx
    by_cases a : x ∈ block i
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hx,a⟩))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨sub hx,a⟩))
  have n := (card_le_card w).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (sub_block le),card_block,card_block] at n
  omega

theorem gain (T : Finset ℕ) (le : i ≤ h)
    (taken : ∀ j, i < j → j ≤ h → ∃ s, tip j s ∈ T) :
    #(T ∩ block i) + (h-i) ≤ #(T ∩ block h) := by
  induction h,le using Nat.le_induction with
  | base => simp
  | succ h le ih =>
    obtain ⟨s,w⟩ := taken (h+1) (by omega) le_rfl
    have a := ih (fun j lo hi => taken j lo (by omega))
    have sub : T ∩ block h ⊆ T ∩ block (h+1) :=
      fun _ mem => mem_inter.mpr ⟨(mem_inter.mp mem).1,sub_block (Nat.le_succ _) (mem_inter.mp mem).2⟩
    have lt : #(T ∩ block h) < #(T ∩ block (h+1)) := by
      apply card_lt_card
      apply (ssubset_iff_of_subset sub).mpr
      exact ⟨_,mem_inter.mpr ⟨w,tip_mem _ _⟩,fun t => tip_fresh h s (mem_inter.mp t).2⟩
    omega

theorem partial_level (miss : tip (i+1) s ∉ S) :
    #(S ∩ block (i+1)) ≤ #(S ∩ block i) + 1 := by
  have sub : S ∩ block (i+1) ⊆ insert (tip (i+1) (!s)) (S ∩ block i) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    rw [mem_insert]
    rcases mem_next.mp b with lo|⟨t,rfl⟩
    · exact Or.inr (mem_inter.mpr ⟨a,lo⟩)
    · have ne : t ≠ s := by rintro rfl; exact miss a
      have eq : t = !s := by cases t <;> cases s <;> trivial
      exact Or.inl (eq ▸ rfl)
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem ends_low (sub : S ⊆ block i) (lt : i < H) (large : 3 ≤ #S) :
    #S ≤ 2 * #(good H S) + 1 := by
  induction i with
  | zero =>
    have c := card_le_card sub
    rw [card_block] at c
    omega
  | succ i ih =>
    by_cases early : S ⊆ block i
    · exact ih early (by omega)
    obtain ⟨y,ys,yo⟩ := not_subset.mp early
    obtain ⟨s,rfl⟩ := (mem_next.mp (sub ys)).resolve_left yo
    have later : tip (i+2) s ∉ S := fun t => tip_fresh (i+1) s (sub t)
    have w : S ∩ block i ⊆ good H S := by
      intro x hx
      obtain ⟨xs,xb⟩ := mem_inter.mp hx
      exact forced_good xs (pierce_down ys later) (pin_domino xb lt s)
    have le := card_le_card w
    have hi := trim sub (Nat.le_succ _)
    omega

theorem above_missing (sub : S ⊆ block H) (bound : i+1 ≤ H)
    (tail : ∀ j, i+1 < j → j ≤ H → ∀ t, tip j t ∈ S)
    (miss : tip (i+1) s ∉ S) (low : S ∩ block i ⊆ good H S) :
    #S ≤ 2 * #(good H S) + 1 := by
  have many (j) (lo : i+1 < j) (hi : j ≤ H) : ∃ t, tip j t ∈ good H S := by
    obtain ⟨t,w⟩ := pin_rail lo hi s
    have cut := pierce_up miss (tail (i+2) (by omega) (by omega) s)
    exact ⟨t,forced_good (tail j lo hi t) cut w⟩
  have b := trim sub bound
  have c := partial_level miss
  have d : #(S ∩ block i) ≤ #(good H S ∩ block (i+1)) := by
    apply card_le_card
    exact subset_inter low (inter_subset_right.trans (sub_block (Nat.le_succ _)))
  have f := gain (good H S) bound many
  have g : #(good H S ∩ block H) ≤ #(good H S) := card_le_card inter_subset_left
  omega

theorem proportion (sub : S ⊆ block H) (odd : #S % 2 = 1) (proper : S ≠ block H)
    (large : 3 ≤ #S) (i : ℕ) (le : i ≤ H) (tail : ∀ j, i < j → j ≤ H → ∀ t, tip j t ∈ S) :
    #S ≤ 2 * #(good H S) + 1 := by
  induction i with
  | zero =>
    have low : block H ⊆ insert 0 S := by
      intro x hx
      obtain ⟨j,hi,t,rfl⟩ := as_tip hx
      by_cases z : j = 0
      · simp [z]
      · exact mem_insert_of_mem (tail j (by omega) hi t)
    have n := (card_le_card low).trans (card_insert_le _ _)
    have m : #S < #(block H) := card_lt_card (ssubset_of_subset_of_ne sub proper)
    rw [card_block] at m n
    omega
  | succ i ih =>
    by_cases full : ∀ s, tip (i+1) s ∈ S
    · apply ih (by omega)
      intro j lo hi t
      by_cases eq : i+1 = j
      · subst j
        exact full t
      · exact tail j (by omega) hi t
    obtain ⟨s,miss⟩ := not_forall.mp full
    by_cases near : tip (i+1) (!s) ∈ S
    · refine above_missing sub le tail miss ?_
      intro x hx
      obtain ⟨xs,xb⟩ := mem_inter.mp hx
      have cut := pierce_rung near (by simpa using miss)
      exact forced_good xs cut (pin_rung xb le)
    by_cases lt : i+1 < H
    · refine above_missing sub le tail miss ?_
      intro x hx
      obtain ⟨xs,xb⟩ := mem_inter.mp hx
      have cut := pierce_up miss (tail (i+2) (by omega) lt s)
      exact forced_good xs cut (pin_domino xb lt s)
    · apply ends_low (i := i) _ (by omega) large
      intro x hx
      have eq : H = i+1 := by omega
      have a : x ∈ block (i+1) := by rw [← eq]; exact sub hx
      rcases mem_next.mp a with old|⟨t,rfl⟩
      · exact old
      · have b : t = s ∨ t = !s := by cases t <;> cases s <;> simp
        rcases b with rfl|rfl
        · exact (miss hx).elim
        · exact (near hx).elim

end DimerLimit.Ladder
