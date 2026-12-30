module

public import SparseColours.FixedTail
public import SparseColours.Obstruction
public import SparseColours.SurplusGraph

/-! Existence and minimality of the excess in the finite graph enumeration. -/

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

open Occ

variable {n k m a u q : ℕ} [NeZero q]

lemma failure_avg (q : ℕ) [NeZero q] (r : ℕ) (h : m ≤ n.choose 2) :
    failureProb (Fin n) q r m = avg (fun ω : Fresh (Fin n) m => 1-feasible q r (edgeBag ω)) := by
  have hh : m ≤ lengthAll (Fin n) := by simpa [lengthAll]
  have nonempty (V : Type) [Fintype V] (h : m ≤ lengthAll V) : Nonempty (Fresh V m) :=
    Fintype.card_pos_iff.mp (fresh_pos h)
  have := nonempty _ hh
  rw [failure_formula q r hh,avg_sub,avg_const]
  simp only [survivesAt,last_list,add_zero,edgeBag]
  congr 2
  exact Subsingleton.elim _ _

/-- A positive failure probability supplies a finite graph, even for a large
fixed number of required errors. -/
lemma some_graph (hq : 3 ≤ q) (hu : 1 ≤ u) :
    ∃ (n m : ℕ) (ω : Fresh (Fin n) m), u ≤ opt q (edgeBag ω) := by
  obtain ⟨C,hC,h⟩ := concentrated_subgraph q hq
  obtain ⟨n,h₁,h₂,h₃⟩ := (h.and ((eventually_ge_atTop (C*((u-1)+1))).and
    (eventually_ge_atTop 4))).exists
  have hm := many_edges (Γ:=1) (n:=n) (by omega)
  have hp := h₁ (u-1) n h₂ (by omega) h₂
  have hpos : 0 < failureProb (Fin n) q (u-1) n := lt_of_lt_of_le (by positivity) hp
  rw [failure_avg _ _ (by omega)] at hpos
  by_contra! hneg
  refine hpos.not_ge (le_trans (avg_le (g:=fun _ => 0) ?_) avg_zero.le)
  intro ω
  have ht := hneg n n ω
  simp [feasible,show opt q (edgeBag ω) ≤ u-1 by omega]

/-- A witness with k vertices and m edges has 3k at most 2m. -/
lemma degree_bound (hq : 3 ≤ q) (ω : Fresh (Fin n) m) (h : witness q u k (edgeBag ω)) :
    3*k ≤ 2*m := by
  let x := edgeBag ω
  have hs := Surplus.stars_total (S:=univ) (g:=x) (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
  have he : x.card = m := by simp [x,edgeBag]
  have hw := sum_le_sum (fun v hv => hq.trans (h.2.1 v hv))
  rw [sum_const,smul_eq_mul,h.1,mul_comm] at hw
  have hl := sum_le_sum_of_subset_of_nonneg (subset_univ (vertices x))
    (f:=fun v => (star x v).card) (fun _ _ _ => Nat.zero_le _)
  rw [hs,he] at hl
  exact hw.trans hl

/-- Transport between labelled words on the support and on the full vertex set. -/
def CountIdentity (q : ℕ) [NeZero q] (u : ℕ) : Prop :=
  ∀ (a k n : ℕ), k ≤ n →
    (univ.filter fun ω : Fresh (Fin n) (k+a) => witness q u k (edgeBag ω)).card =
      n.choose k * patterns q u a k

lemma in_excesses (hc : CountIdentity q u) (hk : k ≤ 2*a)
    (w : Fresh (Fin n) (k+a)) (hw : witness q u k (edgeBag w)) : a ∈ excesses q u := by
  have hkn : k ≤ n := hw.1.symm.le.trans ((vertices (edgeBag w)).card_le_univ.trans_eq
    (Fintype.card_fin _))
  have hp : 0 < (univ.filter fun ω : Fresh (Fin n) (k+a) =>
      witness q u k (edgeBag ω)).card :=
    card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  rw [hc _ _ _ hkn] at hp
  exact ⟨k,hk,Nat.pos_of_mul_pos_left hp⟩

lemma bound_excess (hc : CountIdentity q u) (hq : 3 ≤ q) (ω : Fresh (Fin n) m)
    (h : witness q u k (edgeBag ω)) : k + leastExcess q u ≤ m := by
  have ht := degree_bound hq ω h
  have ha : m-k ∈ excesses q u := by
    generalize he : m-k = a
    obtain rfl : m = k+a := by omega
    exact in_excesses hc (by omega) ω h
  have hs : leastExcess q u ≤ m-k := Nat.sInf_le ha
  omega

end SparseColours.Fixed
