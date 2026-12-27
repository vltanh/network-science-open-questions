module

public import FrontierDepth.Process

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FrontierDepth

variable {A V : Type} [Fintype A] [Fintype V] {H : SimpleGraph A} {G : SimpleGraph V}
  {s : A → ℕ} {k t : ℕ} {b : Bool} {f : A → V}

variable {q : ℕ}

private def near (H : SimpleGraph A) (S : Finset A) (x : A) := S.filter (H.Adj x)

omit [Fintype A] in
private lemma mem_near {H : SimpleGraph A} {S : Finset A} {x y : A} :
    y ∈ near H S x ↔ y ∈ S ∧ H.Adj x y := Finset.mem_filter

theorem line_adj {i j : Fin (t + 1)} :
    (line t).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  SimpleGraph.pathGraph_adj

theorem line_nonempty (t : ℕ) : (univ : Finset (Fin (t + 1))).Nonempty :=
  ⟨0,mem_univ 0⟩

theorem line_positive (ht : 0 < t) (i : Fin (t + 1)) :
    0 < count (line t) univ i := by
  change 0 < #(near (line t) univ i)
  refine card_pos.mpr ?_
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,mem_near.mpr ⟨mem_univ _,line_adj.mpr (Or.inl (by simp [h]))⟩⟩
  · exact ⟨⟨i.val - 1,by omega⟩,mem_near.mpr ⟨mem_univ _,line_adj.mpr
      (Or.inr (by simp; omega))⟩⟩

theorem line_degree (S : Finset (Fin (t + 1))) (i : Fin (t + 1)) :
    count (line t) S i ≤ 2 ∧ (t = 0 → count (line t) S i = 0) := by
  constructor
  · have h : count (line t) S i ≤ #({i.val - 1,i.val + 1} : Finset ℕ) := by
      apply card_le_card_of_injOn (s := near (line t) S i) Fin.val
      · intro j hj
        have a := line_adj.mp (mem_near.mp hj).2
        simp
        omega
      · exact Fin.val_injective.injOn
    exact h.trans card_le_two
  · intro e
    change #(near (line t) S i) = 0
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have a := line_adj.mp (mem_near.mp hj).2
    omega

theorem line_empty (lt : q < k) (h : 0 < t → q + 1 < k) :
    weighted (line t) (fun _ ↦ q) k = ∅ := by
  by_contra ne
  let S := weighted (line t) (fun _ ↦ q) k
  obtain ⟨i,hi,lowest⟩ := exists_min_image S Fin.val (ne_empty_iff_nonempty.mp ne)
  have d : count (line t) S i ≤ 1 := by
    apply (card_le_one (s := near (line t) S i)).mpr
    intro j hj l hl
    obtain ⟨uj,aj⟩ := mem_near.mp hj
    obtain ⟨ul,al⟩ := mem_near.mp hl
    have := lowest j uj
    have := lowest l ul
    rw [line_adj] at aj al
    omega
  have m : k ≤ q + count (line t) S i := weighted_pass (line t) (fun _ ↦ q) k i hi
  have := (line_degree S i).2
  omega

theorem line_full (t : ℕ) (h : k ≤ q ∨ (0 < t ∧ k ≤ q + 1)) :
    weighted (line t) (fun _ ↦ q) k = univ := by
  have p : Pass (line t) (fun _ ↦ q) k univ := by
    intro i _
    change k ≤ q + count (line t) univ i
    rcases h with v | ⟨ht,v⟩
    · omega
    · have := line_positive ht i
      omega
  exact Subset.antisymm (subset_univ _) p.subset

private lemma two_neighbors (S : Finset (Fin (t + 1))) (i : Fin (t + 1)) :
    2 ≤ count (line t) S i ↔
      ∃ a ∈ S, ∃ b ∈ S, a.val + 1 = i.val ∧ i.val + 1 = b.val := by
  change 1 < #(near (line t) S i) ↔ _
  rw [one_lt_card_iff]
  constructor
  · rintro ⟨a,b,ha,hb,ne⟩
    obtain ⟨sa,u⟩ := mem_near.mp ha
    obtain ⟨sb,v⟩ := mem_near.mp hb
    rw [line_adj] at u v
    by_cases h : a.val + 1 = i.val
    · exact ⟨a,sa,b,sb,h,by omega⟩
    · exact ⟨b,sb,a,sa,by omega,by omega⟩
  · rintro ⟨a,sa,b,sb,u,v⟩
    exact ⟨a,b,mem_near.mpr ⟨sa,line_adj.mpr (Or.inr u)⟩,
      mem_near.mpr ⟨sb,line_adj.mpr (Or.inl v)⟩,by omega⟩

/-- Requiring two surviving path neighbors removes the ends of the remaining
    interval in every round. `lem:interval` -/
theorem interval (h : k = q + 2) (r : ℕ) (i : Fin (t + 1)) :
    i ∈ peel (line t) (fun _ ↦ q) k univ r ↔ r ≤ i.val ∧ i.val + r ≤ t := by
  induction r generalizing i with
  | zero =>
    rw [peel]
    exact iff_of_true (mem_univ _) (by omega)
  | succ r ih =>
    subst k
    rw [peel,mem_step,Nat.add_le_add_iff_left,two_neighbors]
    constructor
    · rintro ⟨_,a,ha,b,hb,u,v⟩
      have := (ih a).mp ha
      have := (ih b).mp hb
      omega
    · intro v
      let a : Fin (t + 1) := ⟨i.val - 1,by omega⟩
      let b : Fin (t + 1) := ⟨i.val + 1,by omega⟩
      refine ⟨(ih i).mpr (by omega),a,(ih a).mpr ?_,b,(ih b).mpr ?_,?_,?_⟩ <;>
        simp only [a,b] <;> omega

end FrontierDepth
