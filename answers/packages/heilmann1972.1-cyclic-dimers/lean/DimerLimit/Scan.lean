module

public import DimerLimit.Pressure

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S T e : Finset V}
    {i k j : ℕ} {b : Finset V → ℝ}

theorem inside_mono (h : S ⊆ T) : inside M S ⊆ inside M T :=
  fun _ he => mem_inside.mpr ⟨(mem_inside.mp he).1,(mem_inside.mp he).2.trans h⟩

theorem inside_zero (g : Pairs G) : inside G ∅ = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e h
  obtain ⟨he,sub⟩ := mem_inside.mp h
  have c := card_le_card sub
  rw [g _ he,card_empty] at c
  omega

theorem inside_add (g : Pairs G) (cl : Closed G S) (st : S ⊆ T) (sub : M ⊆ G) :
    #(inside M T) = #(inside M S) + #(inside M (T \ S)) := by
  have eq : inside M T = inside M S ∪ inside M (T \ S) := by
    ext e
    simp only [mem_union,mem_inside]
    constructor
    · rintro ⟨he,u⟩
      by_cases c : e ⊆ S
      · exact .inl ⟨he,c⟩
      exact .inr ⟨he,fun x hx => mem_sdiff.mpr ⟨u hx,fun h => c (cl _ (sub he) x hx h)⟩⟩
    rintro (⟨he,u⟩|⟨he,u⟩)
    · exact ⟨he,u.trans st⟩
    exact ⟨he,u.trans sdiff_subset⟩
  have dj : Disjoint (inside M S) (inside M (T \ S)) := by
    refine disjoint_left.mpr fun e hu hv => ?_
    obtain ⟨he,u⟩ := mem_inside.mp hu
    have v := (mem_inside.mp hv).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #e by rw [g e (sub he)]; decide)
    exact (mem_sdiff.mp (v hx)).2 (u hx)
  rw [eq,card_union_of_disjoint dj]

def Step (G : Edges V) (S T : Finset V) :=
  S ⊆ T ∧ Closed G T ∧ #(T \ S) ≤ #(inside G (T \ S)) + 1 ∧
    (inside G S ≠ G → #(inside G S) < #(inside G T))

theorem next_exists (g : Pairs G) (cl : Closed G S) : ∃ T, Step G S T := by
  by_cases f : inside G S = G
  · exact ⟨S,Subset.refl _,cl,by simp,fun h => (h f).elim⟩
  have ne : (G \ inside G S).Nonempty :=
    sdiff_nonempty.mpr (fun h => f (Subset.antisymm inside_subset h))
  obtain ⟨e,he⟩ := ne
  have ue := (mem_sdiff.mp he).1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #e by rw [g _ ue]; decide)
  let R := G \ inside G S
  have out : ∀ e ∈ R, ∀ v ∈ e, v ∉ S := by
    intro y hy z hz h
    obtain ⟨a,c⟩ := mem_sdiff.mp hy
    exact c (mem_inside.mpr ⟨a,cl y a z hz h⟩)
  obtain ⟨A,va,qa,sa⟩ := patch_exists (g.subset (show R ⊆ G from sdiff_subset)) v
  refine ⟨S ∪ A,subset_union_left,?_,?_,?_⟩
  · intro y hy z hz h
    by_cases s : y ⊆ S
    · exact s.trans subset_union_left
    have m : y ∈ R :=
      mem_sdiff.mpr ⟨hy,fun i => s (mem_inside.mp i).2⟩
    exact (qa _ m z hz ((mem_union.mp h).resolve_left (out _ m _ hz))).trans subset_union_right
  · have a : (S ∪ A) \ S ⊆ A :=
      fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
    have s : inside R A ⊆ inside G ((S ∪ A) \ S) := by
      intro y h
      obtain ⟨i,j⟩ := mem_inside.mp h
      exact mem_inside.mpr ⟨sdiff_subset i,fun z hz =>
        mem_sdiff.mpr ⟨mem_union_right _ (j hz),out _ i _ hz⟩⟩
    exact (card_le_card a).trans (sa.trans (Nat.succ_le_succ (card_le_card s)))
  · intro _
    apply card_lt_card
    refine ⟨inside_mono subset_union_left,fun sub => (mem_sdiff.mp he).2 (sub ?_)⟩
    exact mem_inside.mpr ⟨ue,(qa _ he _ hv va).trans subset_union_right⟩

/-- An increasing scan by closed sets determined by the uncolored union. -/
noncomputable def scan (G : Edges V) : ℕ → Finset V := by
  classical
  exact Nat.rec ∅ fun _ S => if p : ∃ T, Step G S T then p.choose else S

open Classical in
theorem scan_succ (G : Edges V) (i : ℕ) : scan G (i+1) =
    if p : ∃ T, Step G (scan G i) T then p.choose else scan G i := rfl

theorem scan_closed (g : Pairs G) (i : ℕ) : Closed G (scan G i) := by
  classical
  induction i with
  | zero => exact fun _ _ _ _ h => (notMem_empty _ h).elim
  | succ i ih =>
    have p := next_exists g ih
    rw [scan_succ,dite_eq_left p]
    exact p.choose_spec.2.1

theorem scan_step (g : Pairs G) (i : ℕ) : Step G (scan G i) (scan G (i+1)) := by
  classical
  have p := next_exists g (scan_closed g i)
  rw [scan_succ,dite_eq_left p]
  exact p.choose_spec

theorem scan_mono (g : Pairs G) : Monotone (scan G) :=
  monotone_nat_of_le_succ (fun i => (scan_step g i).1)

theorem scan_full (g : Pairs G) : ∃ i, inside G (scan G i) = G := by
  by_contra! h
  have bound (i : ℕ) : i ≤ #(inside G (scan G i)) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih ((scan_step g i).2.2.2 (h i)))
  exact Nat.not_succ_le_self #G ((bound (#G+1)).trans (card_le_card inside_subset))

theorem scan_unit (n : Matching N) (gm : Pairs M) (gn : Pairs N)
    (i : ℕ) :
    let A := scan (M ∪ N) i
    let B := scan (M ∪ N) (i+1)
    #(inside N B) + #(inside M A) ≤ #(inside M B) + #(inside N A) + 1 := by
  intro A B
  have g := edges_union gm gn
  have h : Step (M ∪ N) A B := scan_step g i
  have l := h.2.2.1
  let S := B \ A
  have y : 2 * #(inside N S) ≤ #S := by
    rw [← twice_inside n gn]
    exact card_le_card covered_inside
  have x : #S ≤ #(inside M S) + #(inside N S) + 1 := by
    rw [show inside (M ∪ N) (B \ A) = inside M S ∪ inside N S from filter_union _ _ _] at l
    exact l.trans (Nat.succ_le_succ (card_union_le _ _))
  have cl : Closed (M ∪ N) A := scan_closed g i
  rw [inside_add g cl h.1 subset_union_right, inside_add g cl h.1 subset_union_left]
  change #(inside N A) + #(inside N S) + _ ≤ #(inside M A) + #(inside M S) + _ + _
  omega

end DimerLimit
