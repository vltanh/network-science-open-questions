module

public import MatchingRatio.High
public import Mathlib.Data.Finset.Range

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {f : V → ℕ} {r : ℕ}

def score (f : V → ℕ) (e : Finset V) := ∑ v ∈ e, f v

def upperSet (G : Edges V) (f : V → ℕ) (r i : ℕ) :=
  G.filter fun e => r + i < score f e

def lowerSet (G : Edges V) (f : V → ℕ) (i : ℕ) :=
  G.filter fun e => score f e ≤ i

theorem score_pair (g : Pairs G) (e : ({v,w} : Finset V) ∈ G) (f : V → ℕ) :
    score f {v,w} = f v + f w := by
  have ne : v ≠ w := by rintro rfl; simpa using g _ e
  simp [score,ne]

theorem count_le (r k : ℕ) : (∑ i ∈ range r, if i < k then 1 else 0 : ℝ) = ↑(min r k) := by
  have e : (range r).filter (· < k) = range (min r k) := by ext; simp [lt_min_iff]
  rw [← sum_filter,e,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem middle (r k : ℕ) (h : k ≤ 2*r) :
    (∑ i ∈ range r, ((if r+i < k then 1 else 0) - (if k ≤ i then 1 else 0)) : ℝ) =
      (k : ℝ) - r := by
  have a (i : ℕ) : r+i < k ↔ i < k-r := by omega
  have c (i : ℕ) : (if k ≤ i then 1 else 0 : ℝ) = 1 - (if i < k then 1 else 0) := by
    rcases lt_or_ge i k with p|p
    · simp [p,not_le_of_gt p]
    simp [p,not_lt_of_ge p]
  simp_rw [c,a]
  rw [sum_sub_distrib,sum_sub_distrib,count_le,count_le,sum_const,card_range,nsmul_eq_mul,mul_one]
  have eq : min r (k-r) + min r k = k := by omega
  have e : (↑(min r (k-r)) : ℝ) + ↑(min r k) = ↑k := by exact_mod_cast eq
  linarith

theorem part_count {P : Finset V → Prop} [DecidablePred P] (sub : M ⊆ G) :
    (#(M ∩ G.filter P) : ℝ) = ∑ e ∈ M, if P e then 1 else 0 := by
  have eq : M ∩ G.filter P = M.filter P := by
    ext e
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  rw [eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]


theorem score_sum (g : Pairs G) (lim : ∀ v, f v ≤ r) (m : M ∈ states G A) :
    ∑ i ∈ range r, ((#(M ∩ upperSet G f r i) : ℝ) - #(M ∩ lowerSet G f i)) =
      (∑ v ∈ covered M, (f v : ℝ)) - #M * r := by
  have sub := state_sub m
  unfold upperSet lowerSet
  simp_rw [part_count sub,← sum_sub_distrib]
  rw [sum_comm]
  have dis : (M : Set (Finset V)).PairwiseDisjoint id := by
    intro e he t ht ne
    exact disjoint_left.mpr fun x h k => ne (state_mat m _ he _ ht x h k)
  have const : (#M : ℝ) * r = ∑ _ ∈ M, (r : ℝ) := by simp
  rw [covered,sum_biUnion dis,const,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro e he
  have bound : score f e ≤ 2 * r := by
    obtain ⟨v,w,_,rfl⟩ := card_eq_two.mp (g _ (sub he))
    rw [score_pair g (sub he)]
    have := lim v
    have := lim w
    omega
  simpa [score] using middle r (score f e) bound

end MatchingRatio
