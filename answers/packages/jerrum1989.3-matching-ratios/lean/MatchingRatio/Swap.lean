module

public import MatchingRatio.Basic

public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

@[expose] def exchange (S : Finset V) (M N : Edges V) :=
  inside N S ∪ (M.filter fun e => ¬ e ⊆ S)

@[simp] theorem mem_exchange : e ∈ exchange S M N ↔
    (e ∈ N ∧ e ⊆ S) ∨ (e ∈ M ∧ ¬ e ⊆ S) := by simp [exchange]

theorem exchange_union (S : Finset V) (M N : Edges V) :
    exchange S M N ∪ exchange S N M = M ∪ N := by
  ext e
  simp only [mem_union, mem_exchange]
  tauto

theorem exchange_twice (S : Finset V) (M N : Edges V) :
    exchange S (exchange S M N) (exchange S N M) = M := by
  ext e
  simp only [mem_exchange]
  tauto

omit [DecidableEq V] in
theorem covered_by {x : V} (cl : Closed G S) (hm : M ⊆ G) (he : e ∈ M) (hx : x ∈ e) :
    e ⊆ S ↔ x ∈ S := ⟨fun le => le hx, cl _ (hm he) x hx⟩

theorem exchange_good (cl : Closed (M ∪ N) S) (hm : Matching M) (hn : Matching N) :
    Matching (exchange S M N) := by
  intro e he f hf x ex fx
  rcases mem_exchange.mp he with ⟨en,ei⟩|⟨em,eo⟩ <;>
    rcases mem_exchange.mp hf with ⟨fn,fi⟩|⟨fm,fo⟩
  · exact hn _ en _ fn x ex fx
  · exact (fo ((covered_by cl subset_union_left fm fx).mpr (ei ex))).elim
  · exact (eo ((covered_by cl subset_union_left em ex).mpr (fi fx))).elim
  exact hm _ em _ fm x ex fx

theorem exchange_mass (S : Finset V) (M N : Edges V) (b : Finset V → ℝ) :
    mass b (exchange S M N) * mass b (exchange S N M) = mass b M * mass b N := by
  let r (M : Edges V) := M.filter fun e => ¬ e ⊆ S
  have ev (M N : Edges V) :
      mass b (exchange S M N) = mass b (inside N S) * mass b (r M) := by
    refine prod_union (disjoint_left.mpr fun e he hf => ?_)
    exact (mem_filter.mp hf).2 (mem_inside.mp he).2
  have part (M : Edges V) : mass b M = mass b (inside M S) * mass b (r M) :=
    (prod_filter_mul_prod_filter_not M (fun e => e ⊆ S) b).symm
  rw [ev,ev,part M,part N]
  ring

theorem exchange_mem (cl : Closed (M ∪ N) S)
    (hm : M ∈ ensemble G) (hn : N ∈ ensemble G) :
    exchange S M N ∈ ensemble G := by
  rw [mem_ensemble] at *
  refine ⟨?_, exchange_good cl hm.2 hn.2⟩
  intro e he
  rcases mem_exchange.mp he with h|h
  · exact hn.1 h.1
  exact hm.1 h.1

theorem exchange_free (cl : Closed (M ∪ N) S) (x : V) :
    free (exchange S M N) x ↔ (x ∈ S → free N x) ∧ (x ∉ S → free M x) := by
  constructor
  · intro f
    exact ⟨fun h e he hx => f e (mem_exchange.mpr (.inl ⟨he,
      (covered_by cl subset_union_right he hx).mpr h⟩)) hx,
      fun h e he hx => f e (mem_exchange.mpr (.inr ⟨he,fun a => h (a hx)⟩)) hx⟩
  · intro h e he hx
    rcases mem_exchange.mp he with a|a
    · exact h.1 (a.2 hx) e a.1 hx
    exact h.2 (fun q => a.2 ((covered_by cl subset_union_left a.1 hx).mpr q)) e a.1 hx

theorem edges_union (g : Pairs M) (h : Pairs N) : Pairs (M ∪ N) := by
  intro e he
  exact (mem_union.mp he).elim (g e) (h e)

end MatchingRatio
