module

public import CriticalExit.Witness

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {V I : Type*}

lemma diff_triangle (A B C : Finset V) : #(C \ A) ≤ #(B \ A) + #(C \ B) := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro v hv
  obtain ⟨hc,ha⟩ := mem_sdiff.mp hv
  by_cases h : v ∈ B
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,ha⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hc,h⟩)

namespace Medium
variable (G : Medium V I) {x y : V} {i : I} {n k M : ℕ}

lemma ball_shift (ha : (G.edge i).allows x y) (n : ℕ) :
    G.ball y n ⊆ G.ball x (n+1) := by
  induction n with
  | zero => rw [ball]; exact singleton_subset_iff.mpr (G.one_more (G.center x 0) ha)
  | succ n ih =>
    intro v hv
    rcases (G.ball_step y n v).mp hv with h | ⟨z,hz,j,he⟩
    · exact G.ball_grow _ _ (ih h)
    · exact G.one_more (ih hz) he

theorem ball_cost (cap : ∀ u, #(G.layer u n) ≤ M) (hy : y ∈ G.ball x k) :
    #(G.ball y n \ G.ball x n) ≤ k * M := by
  induction k generalizing y with
  | zero =>
    have h : y = x := by simpa [ball] using hy
    simp [h]
  | succ k ih =>
    rcases (G.ball_step x k y).mp hy with hy | ⟨z,hz,j,he⟩
    · exact (ih hy).trans (Nat.mul_le_mul_right M (Nat.le_succ _))
    rw [Nat.succ_mul]
    refine (diff_triangle _ (G.ball z n) _).trans (Nat.add_le_add (ih hz) ?_)
    exact (card_le_card (show G.ball y n \ G.ball z n ⊆ G.layer z n from fun v hv =>
      mem_sdiff.mpr ⟨G.ball_shift he n (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩)).trans (cap z)

theorem area_cost {S U C Y : Finset V} (cap : ∀ u, #(G.layer u n) ≤ M)
    (hx : x ∈ S) (hc : C ⊆ G.ball x n ∩ U) (hy : Y ⊆ G.layer x n) :
    #C + #(G.area n (U \ C) ((S \ C) ∪ Y)) ≤
      #(G.area n U S) + ((n+1) * M) * #Y := by
  let H := G.area n U S
  let H' := G.area n (U \ C) ((S \ C) ∪ Y)
  let extra := fun y => G.ball y n \ G.ball x n
  have ext0 : C ⊆ H := fun v hv => mem_inter.mpr
    ⟨mem_biUnion.mpr ⟨x,hx,(mem_inter.mp (hc hv)).1⟩, (mem_inter.mp (hc hv)).2⟩
  have sub : H' ⊆ (H \ C) ∪ Y.biUnion extra := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_inter.mp hv
    obtain ⟨inU,no⟩ := mem_sdiff.mp h2
    obtain ⟨z,hz,hit⟩ := mem_biUnion.mp h1
    rcases mem_union.mp hz with ho|ho
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨z,(mem_sdiff.mp ho).1,hit⟩,inU⟩,no⟩)
    by_cases h : v ∈ G.ball x n
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨x,hx,h⟩,inU⟩,no⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨z,ho,mem_sdiff.mpr ⟨hit,h⟩⟩)
  have cost : #(Y.biUnion extra) ≤ ((n+1) * M) * #Y := by
    refine card_biUnion_le.trans ?_
    have k : (∑ y ∈ Y, #(extra y)) ≤ ∑ _ ∈ Y, (n+1)*M :=
      sum_le_sum fun y h => G.ball_cost cap (mem_sdiff.mp (hy h)).1
    simpa only [sum_const, smul_eq_mul, Nat.mul_comm (#Y)] using k
  change #C + #H' ≤ #H + ((n+1) * M) * #Y
  have a := (card_le_card sub).trans (card_union_le _ _)
  have h := card_sdiff_add_card_eq_card ext0
  omega

end Medium
end CriticalExit
