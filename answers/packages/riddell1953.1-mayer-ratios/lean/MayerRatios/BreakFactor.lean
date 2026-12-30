module

public import MayerRatios.BreakCover

@[expose] public section

namespace MayerRatios.Break

open Filter Topology Finset MeasureTheory MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f g : Space d → ℝ}

variable [Fintype ι] {n k : ℕ}

/-- The test on root edges stays entirely in the initial block. -/
lemma test_glue (U : Finset ι) (a : Tree (Branch U)) (b : Tree (Trunk U))
    (r : Option (Trunk U)) {z : ι → Draw d} (hl : last U b z r) (hr : 0 < b.level r) :
    (glue U a b r).tested f g z =
    a.weight f (z ∘ Subtype.val) * b.tested f g (z ∘ Subtype.val) := by
  have hb (j : Branch U) : (glue U a b r).parent j.val ≠ none := by
    intro h
    have hj := (glue U a b r).level_step j.val
    rw [depth_branch,h,level_none] at hj
    have := a.depth_pos j
    omega
  rw [tested,weight_eq U a b r hl,prod_split U]
  simp only [hb,ite_false,prod_const_one,one_mul,parent_trunk,Option.map_eq_none_iff,
    separate,tested,Function.comp_apply,mul_assoc]

def block (t : Tree ι) (f g : Space d → ℝ) (z : ι → Draw d) : ℝ :=
  if Irred t z then t.tested f g z else 0

def blockCost (f g : Space d → ℝ) (p : Split ι k) (z : ι → Draw d) : ℝ :=
  p.2.1.weight f (z ∘ Subtype.val) * block p.2.2 f g (z ∘ Subtype.val)

lemma cost_joined (hn : Fintype.card ι = n+1) (z : ι → Draw d) (p : Plan ι n) :
    blockCost f g p.2 z = if suitable z p then (joined z p).tested f g z else 0 := by
  have h : (joined z p).tested f g z = _ :=
    test_glue (f := f) (g := g) _ p.2.2.1 _ _ (tip_last z p.2) (grade_pos hn z p)
  rw [h,blockCost,block,suitable,mul_ite,mul_zero]

/-- The decomposition holds for every draw. Trees with a priority tie on a level
carry zero weight. -/
lemma pointwise_sum (hn : Fintype.card ι = n+1) (z : ι → Draw d) :
    ∑ p : Plan ι n, blockCost f g p.2 z = ∑ t : Tree ι, t.tested f g z := by
  let S := univ.filter (suitable (n := n) z)
  have hi : Set.InjOn (joined z) ↑S :=
    (joined_inj hn z).mono (fun _ hp => (mem_filter.mp hp).2)
  calc
    _ = ∑ p ∈ S, (joined z p).tested f g z := by
      unfold S
      rw [sum_filter]
      exact sum_congr rfl fun p _ => cost_joined hn z p
    _ = ∑ t ∈ S.image (joined z), t.tested f g z :=
      (sum_image (f := fun t : Tree ι => t.tested f g z) hi).symm
    _ = _ := by
      refine sum_subset (subset_univ _) (fun t _ ht => ?_)
      have hw : t.weight f z = 0 := by
        by_contra h
        obtain ⟨p,hp,he⟩ := joined_cover hn h
        exact ht (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,he⟩)
      rw [tested,hw,zero_mul]

end
end MayerRatios.Break
