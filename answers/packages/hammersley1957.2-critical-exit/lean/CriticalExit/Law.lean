module

public import CriticalExit.Paths

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {V I : Type*} {g : I → Bond V} {s : Finset I} {B C T Y : Finset V}
    {x : V} {p : ℝ}

lemma prob_partition (f : Finset I → Finset V) :
    prob p s (fun o => f o ⊆ B) =
      ∑ C ∈ B.powerset, prob p s (fun o => f o = C) := by
  unfold prob
  rw [sum_comm (s := B.powerset)]
  refine sum_congr rfl fun o _ => ?_
  by_cases h : f o ⊆ B
  · rw [sum_eq_single_of_mem (f o) (mem_powerset.mpr h), ite_eq_left h, ite_eq_left rfl]
    exact fun C _ hn => ite_eq_right (Ne.symm hn)
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun C hC => ite_eq_right ?_
    rintro rfl
    exact h (mem_powerset.mp hC)

theorem core_probability (hx : x ∈ T) (hc : C ⊆ T) :
    prob p s (fun o => core g o T x = C) = closed g s p C T * prob p s (spans g C x) := by
  rw [closed, ite_eq_left hc, ← prob_avoid (D := cut g s C T)
    (spans g C x) (filter_subset _ _) (fun _ hi _ => spans_inert hi)]
  exact prob_congr fun _ ho => core_iff hx hc ho

theorem miss_formula (g : I → Bond V) (s : Finset I) (p : ℝ) (hx : x ∈ B)
    (hd : Disjoint B Y) :
    miss g s p B Y x = ∑ C ∈ B.powerset, closed g s p C (B ∪ Y) * prob p s (spans g C x) := by
  calc
    _ = prob p s (fun o => core g o (B ∪ Y) x ⊆ B) := prob_congr fun _ _ => miss_iff hd
    _ = _ := by
      rw [prob_partition]
      exact sum_congr rfl fun _ hC =>
        core_probability (mem_union_left _ hx) (Subset.trans (mem_powerset.mp hC) subset_union_left)

lemma span_zero (hx : x ∉ C) : prob p s (spans g C x) = 0 := by
  simp [prob, spans, hx]

/-- Each column evaluates to membership, simultaneously at every root. -/
theorem column_cost (g : I → Bond V) (s : Finset I) (p : ℝ) (x : V) (hT : T ⊆ B) :
    (∑ C ∈ B.powerset, closed g s p C T * prob p s (spans g C x)) =
      if x ∈ T then 1 else 0 := by
  rw [← sum_subset (show T.powerset ⊆ B.powerset from powerset_mono.mpr hT)
    (fun C _ hc => by simp [closed, mt mem_powerset.mpr hc])]
  split
  next hx =>
    have h := miss_formula g s p hx (disjoint_empty_right (s := T))
    simpa [miss, prob_full] using h.symm
  next hx =>
    exact sum_eq_zero fun C hC => by rw [span_zero (notMem_mono (mem_powerset.mp hC) hx), mul_zero]

theorem exit_formula (g : I → Bond V) (s : Finset I) (p : ℝ) (hx : x ∈ B)
    (hd : Disjoint B Y) :
    exits g s p B Y x = ∑ C ∈ B.powerset,
      demand (closed g s p) B Y C * prob p s (spans g C x) := by
  unfold exits demand
  simp only [sum_mul]
  rw [sum_comm (s := B.powerset)]
  refine sum_congr rfl fun y hy => ?_
  have hm := miss_formula g s p hx (show Disjoint B {y} from
    disjoint_singleton_right.mpr (fun h => disjoint_left.mp hd h hy))
  simp only [miss, mem_singleton, forall_eq, union_singleton] at hm
  simp only [sub_mul, sum_sub_distrib]
  rw [column_cost g s p x (Subset.refl _), ite_eq_left hx, ← hm]
  exact eq_sub_of_add_eq (prob_compl _)

end CriticalExit
