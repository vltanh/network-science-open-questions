module

public import DimerLimit.Patch

public section

open Finset

namespace DimerLimit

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

@[expose] noncomputable def flipAt (v : V) (p : Edges V × Edges V) :=
  let s := patch (p.1 ∪ p.2) v
  (exchange s p.1 p.2, exchange s p.2 p.1)

theorem flip_inv (v : V) : Function.Involutive (flipAt v) := by
  intro p
  simp only [flipAt,exchange_union,exchange_twice]

theorem exchange_mem (cl : Closed (M ∪ N) S)
    (hm : M ∈ ensemble G) (hn : N ∈ ensemble G) :
    exchange S M N ∈ ensemble G := by
  rw [mem_ensemble] at *
  refine ⟨?_, exchange_good cl hm.2 hn.2⟩
  intro e he
  rcases mem_exchange.mp he with h|h
  · exact hn.1 h.1
  exact hm.1 h.1

theorem transfer (hG : Pairs G) (hm : M ∈ ensemble G) (hn : N ∈ ensemble G)
    (hu : free M u) (hz : free M z) (hv : free N v) (ne : u ≠ z) :
    let p := flipAt v (M,N)
    p.1 ∈ ensemble G ∧ p.2 ∈ ensemble G ∧ free p.1 v ∧ (free p.1 u ∨ free p.1 z) := by
  let S := patch (M ∪ N) v
  have gM := hG.subset (mem_ensemble.mp hm).1
  have gN := hG.subset (mem_ensemble.mp hn).1
  obtain ⟨vs,cl,_⟩ := patch_spec (edges_union gM gN) v
  have cl' : Closed (N ∪ M) S := by rw [union_comm]; exact cl
  have f (y : V) (fy : free M y) (out : y ∉ S) : free (exchange S M N) y := by
    intro e he ye
    rcases mem_exchange.mp he with h|h
    · exact out (h.2 ye)
    exact fy e h.1 ye
  refine ⟨exchange_mem cl hm hn,exchange_mem cl' hn hm, ?_,?_⟩
  · intro e he ve
    rcases mem_exchange.mp he with h|h
    · exact hv e h.1 ve
    exact h.2 (cl _ (mem_union_left _ h.1) v ve vs)
  have esc := escape (mem_ensemble.mp hm).2 (mem_ensemble.mp hn).2 gM gN hu hz hv ne
  exact esc.imp (f u hu) (f z hz)

end DimerLimit
