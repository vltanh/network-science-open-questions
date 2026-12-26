module

public import OddDiameter.Leaves

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x y z v u w t : V} {n : ℕ}

noncomputable def branches (G : V → Finset V) := univ.filter (Branch G)

noncomputable def support (G : V → Finset V) := branches G ∪ branches (rev G)

noncomputable def direct (G : V → Finset V) := univ.filter fun e : V × V =>
  e.2 ∈ G e.1 ∧ Branch G e.1 ∧ Branch (rev G) e.2

noncomputable def dirty (G : V → Finset V) := univ.filter fun e : V × V =>
  e.2 ∈ G e.1 ∧ ¬ Branch G e.1 ∧ Branch (rev G) e.1 ∧ Branch (rev G) e.2

noncomputable def clean (G : V → Finset V) :=
  leaves (support G) (direct G) \ (dirty G).image Prod.snd

lemma mem_branches : x ∈ branches G ↔ Branch G x := by simp [branches]

lemma mem_support : x ∈ support G ↔ Branch G x ∨ Branch (rev G) x := by
  simp [support, mem_branches]

lemma mem_direct : (x,y) ∈ direct G ↔ y ∈ G x ∧ Branch G x ∧ Branch (rev G) y := by
  simp [direct]

lemma mem_dirty : (x,y) ∈ dirty G ↔ y ∈ G x ∧ ¬ Branch G x ∧ Branch (rev G) x ∧
    Branch (rev G) y := by simp [dirty]

theorem branch_load (G : V → Finset V) :
    (∑ v ∈ branches G, load G v) = excess G := by
  apply sum_subset (subset_univ _)
  intro v _ hv
  rw [mem_branches] at hv
  unfold Branch at hv
  unfold load
  omega

theorem surplus (G : V → Finset V) :
    (∑ v, ((G v).card - 2)) + (branches G).card = excess G := by
  unfold branches
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold load Branch
  split <;> omega

theorem one_degree (G : V → Finset V) (x : V) :
    (G x).card + (branches G).card ≤ excess G + 2 := by
  have hs := single_le_sum (f := fun v => (G v).card - 2) (fun _ _ => Nat.zero_le _)
    (mem_univ x)
  have := surplus G
  omega

theorem two_degrees (G : V → Finset V) (he : x ≠ y) :
    (G x).card + (G y).card + (branches G).card ≤ excess G + 4 := by
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun v => (G v).card - 2)
    (subset_univ ({x,y} : Finset V)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using he), sum_singleton] at hs
  have := surplus G
  omega

omit [Fintype V] in
lemma after_small (h : Within G n) (hs : ¬ HasRun G 2) (he : y ∈ G x)
    (hx : ¬ Branch G x) : Branch G y := by
  by_contra hy
  obtain ⟨u, hu⟩ := h.singleton hx
  obtain ⟨v, hv⟩ := h.singleton hy
  rw [hu, mem_singleton] at he
  exact hs ⟨x, v, .step (by rw [hu, he]) (.step hv (.stop _))⟩

lemma before_small (h : Within G n) (hs : ¬ HasRun (rev G) 2) (he : y ∈ G x)
    (hy : ¬ Branch (rev G) y) : Branch (rev G) x :=
  after_small h.reverse hs (mem_rev.mpr he) hy

lemma arc_count (h : Within G n) :
    (univ.filter fun e : V × V => e.2 ∈ G e.1 ∧ Branch (rev G) e.2).card =
      excess G + (branches (rev G)).card := by
  let A := univ.filter fun e : V × V => e.2 ∈ G e.1 ∧ Branch (rev G) e.2
  have hf : Set.MapsTo Prod.snd (A : Set (V × V)) (branches (rev G)) :=
    fun _ he => mem_branches.mpr (mem_filter.mp he).2.2
  have ht : ∀ v ∈ branches (rev G), (A.filter fun e => e.2 = v).card = load (rev G) v + 1 := by
    intro v hv
    rw [h.reverse.load_add]
    refine card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      obtain ⟨hm, he⟩ := mem_filter.mp he
      rw [mem_rev, ← he]
      exact (mem_filter.mp hm).2.1
    · intro a ha b hb he
      exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    · intro u hu
      exact ⟨(u,v), by simp [A, mem_rev.mp hu, mem_branches.mp hv], rfl⟩
  change A.card = _
  rw [card_eq_sum_card_fiberwise hf, sum_congr rfl ht, sum_add_distrib,
    branch_load, rev_excess h, ← card_eq_sum_ones]

lemma edge_budget (h : Within G n) (hs : ¬ HasRun (rev G) 2) :
    (direct G).card + (dirty G).card + Fintype.card V ≤
      excess G + (branches (rev G)).card + (support G).card := by
  let R := univ.filter fun e : V × V => e.2 ∈ G e.1 ∧ e.1 ∉ support G
  have hr : (univ \ support G).card ≤ R.card := by
    apply card_le_card_of_surjOn Prod.fst
    intro v hv
    obtain ⟨u, hu⟩ := card_pos.mp (h.positive v)
    exact ⟨(v,u), by simp [R, hu, (mem_sdiff.mp hv).2], rfl⟩
  have ht : (direct G ∪ dirty G) ∪ R ⊆
      univ.filter fun e : V × V => e.2 ∈ G e.1 ∧ Branch (rev G) e.2 := by
    rintro ⟨u,v⟩ he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp he with hm|hm
    · rcases mem_union.mp hm with hd|hd
      · exact ⟨(mem_direct.mp hd).1, (mem_direct.mp hd).2.2⟩
      · exact ⟨(mem_dirty.mp hd).1, (mem_dirty.mp hd).2.2.2⟩
    · obtain ⟨he, hn⟩ := (mem_filter.mp hm).2
      exact ⟨he, by_contra fun hh => hn (mem_support.mpr (.inr (before_small h hs he hh)))⟩
  have ha : Disjoint (direct G) (dirty G) := by
    apply disjoint_left.mpr
    rintro ⟨u,v⟩ hd hh
    exact (mem_dirty.mp hh).2.1 (mem_direct.mp hd).2.1
  have hb : Disjoint (direct G ∪ dirty G) R := by
    apply disjoint_left.mpr
    rintro ⟨u,v⟩ hd hh
    apply (mem_filter.mp hh).2.2
    rw [mem_support]
    rcases mem_union.mp hd with he|he
    · exact .inl (mem_direct.mp he).2.1
    · exact .inr (mem_dirty.mp he).2.2.1
  have hh := card_le_card ht
  rw [card_union_of_disjoint hb, card_union_of_disjoint ha, arc_count h] at hh
  rw [card_univ_sdiff] at hr
  omega

end OddDiameter
