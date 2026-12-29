module

public import FiberBound.CubicCount

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

namespace Count

/-- A shortest path containing the incoming port. -/
def leaf (i : Direction) := univ.filter fun u => (Price.offset i u).val ≤ 3

lemma leaf_size : ∀ i : Direction, #(leaf i) = 4 := by decide

lemma leaf_edges : ∀ i : Direction, cycleCount (leaf i) = 3 := by decide

lemma leaf_port : ∀ i : Direction, #((leaf i).filter fun u => port u = i) = 2 := by decide

def region (n : ℕ) :=
  ((core Direction (n+1)) ×ˢ (univ : Finset Seat)).filter
    (fun v => v.1 ∈ core Direction n ∨ ∃ i, up v.1 = some i ∧ v.2 ∈ leaf i)

variable {n : ℕ} {x : TreeNode}

lemma region_whole (h : x ∈ core Direction n) : seats (region n) x = univ := by
  have hl : x ∈ core Direction (n+1) := mem_core.mpr (Nat.le_succ_of_le (mem_core.mp h))
  ext u
  simp only [mem_seats,region,mem_filter,mem_product,hl,h,mem_univ,true_or,and_self]

lemma region_leaf (h : x ∈ core Direction (n+1)) (hm : x ∉ core Direction n)
    {i : Direction} (hu : up x = some i) : seats (region n) x = leaf i := by
  ext u
  simp only [mem_seats,region,mem_filter,mem_product,h,hm,hu,mem_univ,Option.some.injEq,
    and_self,false_or,true_and]
  simp

lemma region_data (h : x ∈ core Direction (n+1)) :
    (#(seats (region n) x):ℝ) =
      4 + 6 * (if x ∈ core Direction n then 1 else 0) ∧
    (cycleCount (seats (region n) x):ℝ) =
      3 + 7 * (if x ∈ core Direction n then 1 else 0) := by
  by_cases hi : x ∈ core Direction n
  · rw [region_whole hi,ite_eq_left hi,show cycleCount univ = 10 by decide]
    norm_num [Seat]
  · cases hu : up x with
    | none => simp [up_none.mp hu] at hi
    | some j =>
      rw [region_leaf h hi hu,leaf_size,leaf_edges,ite_eq_right hi]
      norm_num

lemma region_income (h : x ∈ core Direction (n+1)) :
    (incoming (region n) x:ℝ) = 2 - if x = 1 then 2 else 0 := by
  cases hu : up x with
  | none => simp [incoming,up_none.mp hu]
  | some j =>
    have hne : x ≠ 1 := by rintro rfl; simp at hu
    have hp : step j*x ∈ core Direction n := by
      rw [mem_core,(parent hu).2] at h
      exact mem_core.mpr (Nat.le_of_succ_le_succ h)
    rw [incoming,hu,Option.elim_some,ite_eq_right hne,sub_zero,across,region_whole hp,inter_univ]
    by_cases hi : x ∈ core Direction n
    · rw [region_whole hi]
      exact_mod_cast two_positions j
    · rw [region_leaf h hi hu]
      exact_mod_cast leaf_port j

lemma region_base (n : ℕ) : base (region n) = core Direction (n+1) := by
  ext x
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (mem_filter.mp hv).1).1
  · intro h
    rw [mem_base,← card_pos]
    have hs := (region_data h).1
    have hp : 0 < (#(seats (region n) x):ℝ) := by rw [hs]; split <;> norm_num
    exact_mod_cast hp


lemma ballCard (n : ℕ) :
    (#(core Direction (n+1)):ℝ) = 4 * #(core Direction n) + 2 := by
  exact_mod_cast ball_card Direction 4 rfl n

lemma oldCount (n : ℕ) :
    ∑ x ∈ core Direction (n+1), (if x ∈ core Direction n then (1:ℝ) else 0) =
      #(core Direction n) := by
  convert old_count Direction n using 1
  congr!

lemma rootCount (n : ℕ) :
    ∑ x ∈ core Direction (n+1), (if x = 1 then (2:ℝ) else 0) = 2 := by
  convert root_count Direction (n+1) 2 using 1
  congr!

lemma region_card (n : ℕ) : (#(region n):ℝ) = 22 * #(core Direction n) + 8 := by
  rw [card_base,region_base,Nat.cast_sum,sum_congr rfl (fun _ h => (region_data h).1),
    sum_add_distrib,← mul_sum,oldCount,sum_const,nsmul_eq_mul,ballCard]
  ring

lemma region_edges (n : ℕ) :
    ∑ v ∈ region n, induced joined (region n) v = 2 * (27 * #(core Direction n) + 8) := by
  rw [edge_sum,region_base,sum_add_distrib,sum_congr rfl (fun _ h => (region_data h).2),
    sum_congr rfl (fun _ h => region_income h),sum_add_distrib,← mul_sum,oldCount,
    sum_sub_distrib,rootCount,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,ballCard]
  ring

end Count

open Cubic.Count

/-- Companion Proposition 14 `prop:decagonFinite`.
Tree balls with partial leaf decagons approach the finite upper bound 27/11. -/
theorem decagonFinite : IsLUB (finiteScores joined) (27/11) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨K,hK,rfl⟩
    exact (div_le_iff₀ (by exact_mod_cast card_pos.mpr hK)).mpr (finite_upper K)
  intro y hy
  by_contra! hc
  have hp : 0 < 54 - 22 * y := by linarith
  obtain ⟨j,hj⟩ := exists_nat_gt ((8*y-16)/(54-22*y))
  obtain ⟨n,hn⟩ := ((ball_grows Direction 4 (by decide) rfl).eventually
    (Filter.eventually_ge_atTop j)).exists
  have hpos : 0 < (#(Count.region n):ℝ) := by rw [region_card]; positivity
  have hne : (Count.region n).Nonempty := card_pos.mp (by exact_mod_cast hpos)
  have hh := hy ⟨Count.region n,hne,rfl⟩
  rw [div_le_iff₀ hpos,region_card,region_edges] at hh
  have hk : (8*y-16)/(54-22*y) < (#(core Direction n):ℝ) :=
    hj.trans_le (by exact_mod_cast hn)
  rw [div_lt_iff₀ hp] at hk
  linarith

end Cubic

end FiberBound
