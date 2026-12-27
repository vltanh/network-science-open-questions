module

public import MatchingRatio.Score

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}


variable {r : ℕ} {f : V → ℕ}

theorem sum_holes (f : V → ℕ) (m : M ∈ states G A) :
    (∑ v ∈ covered M, (f v : ℝ)) + (∑ v ∈ A, (f v : ℝ)) = ∑ v, (f v : ℝ) := by
  have eq : covered M = Aᶜ := by
    ext v
    rw [mem_compl,← state_free m,free_iff,not_not]
  rw [eq,← sum_union disjoint_compl_left,show Aᶜ ∪ A = univ by ext; simp]

theorem score_gap (g : Pairs G) (lim : ∀ v, f v ≤ r) (fu : f u = r) (fz : f z = r)
    (ne : u ≠ z) (m : M ∈ states G ∅) (n : N ∈ states G {u,z}) :
    ∑ i ∈ range r,
      (((#(M ∩ upperSet G f r i) : ℝ) - #(N ∩ upperSet G f r i)) -
        ((#(M ∩ lowerSet G f i) : ℝ) - #(N ∩ lowerSet G f i))) = (r : ℝ) := by
  have i := state_count g m
  have j := state_count g n
  rw [card_empty] at i
  rw [card_pair ne] at j
  have counts : (#M : ℝ) = #N + 1 := by
    exact_mod_cast (show #M = #N + 1 by omega)
  have am := sum_holes f m
  have an := sum_holes f n
  rw [sum_empty,add_zero] at am
  rw [sum_insert (by simp [ne]),sum_singleton,fu,fz] at an
  have a := score_sum g lim m
  have c := score_sum g lim n
  simp only [sum_sub_distrib] at a c ⊢
  rw [counts] at a
  linarith

theorem Model.layer_sum (h : Model G b K) (lim : ∀ v, f v ≤ r) (fu : f u = r) (fz : f z = r)
    (ne : u ≠ z) :
    ∑ i ∈ range r, (gain G b {u,z} (upperSet G f r i) - gain G b {u,z} (lowerSet G f i)) =
      C G b u z * r := by
  simp_rw [h.gain_eq,← sum_sub_distrib,← mul_sub]
  rw [sum_comm]
  have mk : C G b u z = ∑ p ∈ both G ∅ {u,z}, pair G b p := by
    rw [rect,h.unit,one_mul,C]
  rw [mk,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum,score_gap h.graph lim fu fz ne (mem_product.mp hp).1 (mem_product.mp hp).2]

end MatchingRatio
