module

public import DimerLimit.Symmetry

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

variable {x : Finset V → ℝ} {r : ℝ} {k : ℕ}

def touches (F : Edges V) (e : Finset V) := #(F.filter fun S => e ⊆ S)

theorem block_sum (x : Finset V → ℝ) (G F : Edges V) :
    (∑ e ∈ G, (touches F e : ℝ) * x e) = ∑ S ∈ F, ∑ e ∈ inside G S, x e := by
  simp only [inside,touches,sum_filter]
  rw [sum_comm (s := F)]
  refine sum_congr rfl ?_
  intro e _
  rw [← sum_filter]
  simp

theorem block_score (M F : Edges V) :
    (∑ e ∈ M, (touches F e : ℝ)) = ∑ S ∈ F, (#(inside M S) : ℝ) := by
  simpa using block_sum (fun _ => 1) M F

theorem odd_bound (g : Pairs M) (m : Matching M) (o : #S % 2 = 1) :
    (#(inside M S) : ℝ) ≤ ((#S : ℝ) - 1) / 2 := by
  have c := card_le_card (covered_inside (M := M) (S := S))
  rw [twice_inside m g] at c
  have r : 2 * #(inside M S) + 1 ≤ #S := by omega
  have l : 2 * (#(inside M S) : ℝ) + 1 ≤ #S := by exact_mod_cast r
  linarith

theorem block_test (g : Pairs G) (t : Tests G x)
    (F : Edges V) (nf : F.Nonempty)
    (odd : ∀ S ∈ F, #S % 2 = 1)
    (disj : ∀ S ∈ F, ∀ L ∈ F, S ≠ L → Disjoint S L)
    (inv : Invariant G x (touches F)) :
    ∃ S ∈ F, 1 ≤ defect G x S := by
  have c : ∀ e ∈ G, touches F e ≤ 2 := by
    intro e h
    refine le_trans (b := 1) (card_le_one.mpr ?_) (by decide)
    intro S hs L hl
    obtain ⟨f,i⟩ := mem_filter.mp hs
    obtain ⟨a,j⟩ := mem_filter.mp hl
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #e by rw [g e h]; decide)
    by_contra ne
    exact disjoint_left.mp (disj _ f _ a ne) (i hw) (j hw)
  obtain ⟨M,hm,s⟩ := t _ c inv
  obtain ⟨a,d⟩ := mem_ensemble.mp hm
  rw [block_sum,block_score] at s
  by_contra! fail
  apply s.not_gt
  apply sum_lt_sum_of_nonempty nf
  intro S h
  have bad := fail S h
  rw [defect_eq g] at bad
  refine (odd_bound (g.subset a) d (odd _ h)).trans_lt ?_
  linarith

variable [Fintype V]

theorem block_invariant (g : Pairs G) (x : Finset V → ℝ) (r : ℝ) (k : ℕ) :
    Invariant G x (touches (blocks univ (defect G x) r k)) := by
  intro π h e _
  let F := blocks univ (defect G x) r k
  have eq : F.map (lift π) = F := by
    refine same_map fun S hs => ?_
    obtain ⟨⟨_,o⟩,f,c⟩ := mem_blocks.mp hs
    exact mem_blocks.mpr ⟨⟨subset_univ _,by simpa using o⟩,(h.odd g S).trans f,by simpa using c⟩
  have fc : (F.filter (fun S => e ⊆ S)).map (lift π) =
      F.filter (fun S => e.map π ⊆ S) := by
    ext L
    have onto : L ∈ F → ∃ S ∈ F, lift π S = L := by
      intro hl
      exact mem_map.mp (show L ∈ F.map (lift π) from by rw [eq]; exact hl)
    constructor
    · intro hl
      obtain ⟨S,hs,rfl⟩ := mem_map.mp hl
      obtain ⟨s,d⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨?_,map_subset_map.mpr d⟩
      simpa only [eq] using (mem_map' (lift π)).mpr s
    · intro hl
      obtain ⟨hL,d⟩ := mem_filter.mp hl
      obtain ⟨S,s,rfl⟩ := onto hL
      exact mem_map.mpr ⟨S,mem_filter.mpr ⟨s,map_subset_map.mp d⟩,rfl⟩
  exact (congrArg card fc).symm.trans (card_map _)

/-- The constraints of the matching polytope follow from comparison
with integral matchings on invariant costs in {0,1,2}. -/
theorem matching_rows (g : Pairs G) (hx : ∀ e ∈ G, 0 ≤ x e) (t : Tests G x) :
    (∀ v, (∑ e ∈ incident G v, x e) ≤ 1) ∧
    (∀ S : Finset V, #S % 2 = 1 → 2 * (∑ e ∈ inside G S, x e) ≤ (#S : ℝ) - 1) := by
  have hs := t.degree g
  refine ⟨fun v => sub_nonneg.mp (hs v),?_⟩
  intro S h
  by_contra! lose
  have bad : defect G x S < 1 := by rw [defect_eq g]; linarith
  obtain ⟨r,k,lt,m,nf⟩ := min_blocks (W := univ) ⟨subset_univ _,h⟩ bad
  obtain ⟨L,hl,d⟩ := block_test g t _ nf
    (fun _ p => (mem_blocks.mp p).1.2)
    (fun _ a _ c => disjoint_blocks g hx hs m a c)
    (block_invariant g x r k)
  exact lt.not_ge (d.trans (mem_blocks.mp hl).2.1.le)

end DimerLimit
