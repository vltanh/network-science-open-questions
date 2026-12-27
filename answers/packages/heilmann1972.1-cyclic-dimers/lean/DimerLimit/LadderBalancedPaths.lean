module

public import DimerLimit.LadderBalancedUpper

@[expose] public section

open Finset

namespace DimerLimit.Ladder

variable {H i j k x y : ℕ} {s t : Bool} {e : Finset ℕ} {M N K : Edges ℕ}

structure Line (H i : ℕ) (s : Bool) (M : Edges ℕ) : Prop where
  feasible : M ∈ ensemble (graph i)
  full : #M = i
  hole : free M (tip i s)
  value : wt H i M = 1

theorem Line.advance (p : Line H i s M) (lt : i < H) :
    Line H (i+1) (!s) (insert (rail i s) M) := by
  refine ⟨add_rail p.feasible p.hole,?_,?_,?_⟩
  · rw [insert_size p.feasible (rail_mem _ _),p.full]
  · intro e he xe
    rw [mem_insert] at he
    rcases he with rfl|he
    · simp only [rail,mem_insert,mem_singleton] at xe
      rcases xe with eq|eq
      · exact tip_fresh i (!s) (eq.symm ▸ tip_mem i s)
      · exact tips_ne i s eq.symm
    · exact tip_free (mem_ensemble.mp p.feasible).1 (!s) _ he xe
  · rw [wt_rail lt p.feasible,p.value]

theorem line (le : i ≤ H) (s : Bool) : ∃ M, Line H i s M := by
  induction i generalizing s with
  | zero => exact ⟨∅,by constructor <;> simp [Matching,free,wt_empty]⟩
  | succ i ih =>
    obtain ⟨M,p⟩ := ih (by omega) (!s)
    exact ⟨_,by simpa using p.advance le⟩

theorem via (lt : i < j) (le : j ≤ H) (s : Bool) :
    ∃ t M, Line H j t M ∧ rail i s ∈ M := by
  induction j,lt using Nat.le_induction with
  | base =>
    obtain ⟨M,p⟩ := line (show i ≤ H by omega) s
    exact ⟨_,_,p.advance le,mem_insert_self _ _⟩
  | succ j lt ih =>
    obtain ⟨t,M,p,em⟩ := ih (by omega)
    exact ⟨_,_,p.advance le,mem_insert_of_mem em⟩

noncomputable def walk (i x : ℕ) (K : Edges ℕ) :=
  event (graph i) fun M => #M = i ∧ free M x ∧ K ⊆ M

theorem mem_walk : M ∈ walk i x K ↔ M ∈ ensemble (graph i) ∧ #M = i ∧ free M x ∧ K ⊆ M := by
  rw [walk,mem_event,mem_ensemble]

theorem walk_sub (i x : ℕ) (K : Edges ℕ) : walk i x K ⊆ ensemble (graph i) :=
  fun _ h => (mem_walk.mp h).1

theorem Line.mass (p : Line H i s M) (sub : K ⊆ M) :
    1 ≤ total H i (walk i (tip i s) K) := by
  have em := mem_walk.mpr ⟨p.feasible,p.full,p.hole,sub⟩
  exact p.value.ge.trans (single_le_sum (fun N _ => wt_nonneg_all H i N) em)

theorem walk_rung (hx : x ∈ block i) (hm : M ∈ walk i x K) :
    insert (rung i) M ∈ walk (i+1) x (insert (rung i) K) := by
  obtain ⟨p,c,f,k⟩ := mem_walk.mp hm
  refine mem_walk.mpr ⟨add_rung p,?_,?_,insert_subset_insert _ k⟩
  · rw [insert_size p (rung_mem _),c]
  · intro e he xe
    rw [mem_insert] at he
    rcases he with rfl|he
    · obtain ⟨t,rfl⟩ := rung_tip_cases xe
      exact tip_fresh i t hx
    · exact f e he xe

theorem walk_domino (hx : x ∈ block i) (hm : M ∈ walk i x K) :
    double (i+1) M ∈ walk (i+2) x (double (i+1) K) := by
  obtain ⟨p,c,f,k⟩ := mem_walk.mp hm
  refine mem_walk.mpr ⟨double_ok p,?_,?_,insert_subset_insert _ (insert_subset_insert _ k)⟩
  · rw [double_size (keep p),c]
  · have no (s) (eq : x = tip (i+1) s ∨ x = tip (i+2) s) : False := by
      rcases eq with rfl|rfl
      · exact tip_fresh i s hx
      · exact tip_fresh (i+1) s (sub_block (Nat.le_succ _) hx)
    intro e he xe
    simp only [double,mem_insert] at he
    rcases he with rfl|rfl|he
    · exact no true (by simpa only [rail,mem_insert,mem_singleton] using xe)
    · exact no false (by simpa only [rail,mem_insert,mem_singleton] using xe)
    · exact f _ he xe

theorem walk_mono {L : Edges ℕ} (sub : K ⊆ L) : walk i x L ⊆ walk i x K := by
  intro M hm
  obtain ⟨p,c,f,k⟩ := mem_walk.mp hm
  exact mem_walk.mpr ⟨p,c,f,sub.trans k⟩

noncomputable def byRung (i x : ℕ) (K : Edges ℕ) :=
  (walk i x K).image fun M => insert (rung i) M

noncomputable def byDomino (i x : ℕ) (K : Edges ℕ) :=
  (walk i x K).image (double (i+1))

theorem byRung_sub (hx : x ∈ block i) (K : Edges ℕ) :
    byRung i x K ⊆ walk (i+1) x (insert (rung i) K) :=
  image_subset_iff.mpr fun _ hm => walk_rung hx hm

theorem byDomino_sub (hx : x ∈ block i) (K : Edges ℕ) :
    byDomino i x K ⊆ walk (i+2) x (double (i+1) K) :=
  image_subset_iff.mpr fun _ hm => walk_domino hx hm

theorem byRung_value (lt : i < H) (x : ℕ) (K : Edges ℕ) :
    total H (i+1) (byRung i x K) = total H i (walk i x K) / 2 := by
  rw [byRung,total,sum_image ((insert_inj (rung_mem _)).mono (walk_sub _ _ _)),total,sum_div]
  exact sum_congr rfl fun M hm => wt_rung lt (walk_sub _ _ _ hm)

theorem byDomino_value (lt : i+1 < H) (x : ℕ) (K : Edges ℕ) :
    total H (i+2) (byDomino i x K) = total H i (walk i x K) / 2 := by
  rw [byDomino,total,sum_image ((double_inj _).mono (walk_sub _ _ _)),total,sum_div]
  exact sum_congr rfl fun M hm => wt_double lt (walk_sub _ _ _ hm)

theorem step_lower (lt : i < H) (hx : x ∈ block i) (K : Edges ℕ) :
    total H i (walk i x K) / 2 ≤ total H (i+1) (walk (i+1) x K) := by
  rw [← byRung_value lt]
  exact total_mono _ _ ((byRung_sub hx K).trans (walk_mono (subset_insert _ _)))

theorem walk_lower (lt : i+1 < H) (hx : x ∈ block i) (K : Edges ℕ) :
    total H (i+1) (walk (i+1) x K) / 2 + total H i (walk i x K) / 2 ≤
      total H (i+2) (walk (i+2) x K) := by
  rw [← byRung_value lt,← byDomino_value lt]
  have sep : Disjoint (byRung (i+1) x K) (byDomino i x K) := by
    apply disjoint_left.mpr
    intro N hr hd
    obtain ⟨M,_,eq⟩ := mem_image.mp hr
    have rn : rung (i+1) ∈ N := by rw [← eq]; simp
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hd
    have out := fresh_edge (rung_mem (i+1)) (mem_ensemble.mp (keep (walk_sub _ _ _ hm))).1
    simp [double,rung_rail_ne,out] at rn
  rw [total,total,← sum_union sep]
  apply total_mono
  refine union_subset ?_ ?_
  · exact (byRung_sub (sub_block (Nat.le_succ _) hx) K).trans (walk_mono (subset_insert _ _))
  · exact (byDomino_sub hx K).trans (walk_mono fun e he => by simp [double,he])

end DimerLimit.Ladder
