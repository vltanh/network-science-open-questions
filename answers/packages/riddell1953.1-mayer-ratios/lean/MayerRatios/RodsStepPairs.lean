module

public import MayerRatios.RodsStepBounds
public import MayerRatios.BarrierLapOrder

@[expose] public section

namespace MayerRatios.Rods.Grid

open Finset SimpleGraph Barrier.Interval
open scoped Classical
noncomputable section

variable {ι κ : Type} {m N : ℕ} {w : ℕ → ℝ}

def edge (m : ℕ) (w : ℕ → ℝ) (u : ι → ℕ) (e : Sym2 ι) : ℝ :=
  factor m w (u e.out.1) (u e.out.2)

lemma edge_eq (m : ℕ) (w : ℕ → ℝ) (u : ι → ℕ) (i j : ι) :
    edge m w u s(i,j) = factor m w (u i) (u j) := by
  unfold edge
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(i,j)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b]
  unfold factor
  rw [add_comm (u j-u i)]

lemma edge_map (m : ℕ) (w : ℕ → ℝ) (e : ι ↪ κ) {u : ι → ℕ} {v : κ → ℕ}
    (he : ∀ i, v (e i) = u i) (j : Sym2 ι) : edge m w v (e.sym2Map j) = edge m w u j := by
  induction j using Sym2.ind with
  | _ i j =>
    rw [Function.Embedding.sym2Map_apply,Sym2.map_mk,edge_eq,edge_eq,he,he]

lemma zero_of_near {i j : ℕ} (h : i-j+(j-i) ≤ m) : factor m w i j = 0 := by
  exact sum_eq_zero fun k _ => ite_eq_right (by omega)

lemma one_of_far (ht : ∑ k ∈ range (m+1), w k = 1) {i j : ℕ} (h : 2*m+1 ≤ j-i) :
    factor m w i j = 1 := by
  refine Eq.trans (sum_congr rfl fun k hk => ?_) ht
  exact ite_eq_left (by have := mem_range.mp hk; omega)

variable [Fintype ι]

def bonds (m : ℕ) (w : ℕ → ℝ) (u : ι → ℕ) :=
  ∏ e ∈ Region.pairs ι, edge m w u e

lemma prefix_eq (m : ℕ) (w : ℕ → ℝ) (N : ℕ) (u : ι → ℕ) :
    prefixWeight m w N u = if ∀ i, u i < N then bonds m w u else 0 := rfl

lemma bonds_relabel [Fintype κ] (m : ℕ) (w : ℕ → ℝ) (e : ι ≃ κ)
    {u : ι → ℕ} {v : κ → ℕ} (he : ∀ i, v (e i) = u i) :
    bonds m w v = bonds m w u := by
  have hm : Region.pairs κ = (Region.pairs ι).map e.toEmbedding.sym2Map := by
    unfold Region.pairs
    rw [← Finset.coe_inj]
    push_cast
    rw [← edgeSet_map,SimpleGraph.map_top (f := e.toEmbedding) e.surjective]
  rw [bonds,bonds,hm,prod_map]
  exact prod_congr rfl fun j _ => edge_map m w e.toEmbedding he j

lemma prefix_relabel [Fintype κ] (m : ℕ) (w : ℕ → ℝ) (N : ℕ) (e : ι ≃ κ)
    {u : ι → ℕ} {v : κ → ℕ} (he : ∀ i, v (e i) = u i) :
    prefixWeight m w N v = prefixWeight m w N u := by
  rw [prefix_eq,prefix_eq,bonds_relabel m w e he]
  refine if_congr ?_ rfl rfl
  simp only [← e.forall_congr_right,he]

/-- Pair factors involving the last particle separate from the remaining product. -/
lemma bonds_option (m : ℕ) (w : ℕ → ℝ) (u : Option ι → ℕ) :
    bonds m w u = bonds m w (u ∘ some) * ∏ i, factor m w (u (some i)) (u none) := by
  rw [bonds,pairs_decomp,prod_union (pairs_disjoint _),prod_map,prod_map]
  congr 1
  · exact prod_congr rfl fun j _ =>
      edge_map m w (later ι) (u := u ∘ some) (v := u) (fun _ => rfl) j
  exact prod_congr rfl fun i _ => edge_eq m w u (some i) none

lemma bonds_zero {u : ι → ℕ} {i j : ι} (hij : i ≠ j) (h : u i-u j+(u j-u i) ≤ m) :
    bonds m w u = 0 := by
  have he : s(i,j) ∈ Region.pairs ι := by simpa [Region.pairs] using hij
  refine prod_eq_zero he ?_
  rw [edge_eq,zero_of_near h]

lemma separation {u : ι → ℕ} (hu : bonds m w u ≠ 0) {i j : ι} (hij : i ≠ j)
    (h : u i ≤ u j) : m+1 ≤ u j-u i := by
  by_contra hn
  exact hu (bonds_zero hij (by omega))

end
end MayerRatios.Rods.Grid
