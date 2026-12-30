module

public import MayerRatios.Bfs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace MayerRatios.Nbc

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {u v : V} {c : V → ℝ} {e e' : Sym2 V} {F H : Finset (Sym2 V)}

/-- Rank an edge by its lower endpoint coordinate, then by the upper coordinate. -/
def edgeKey (c : V → ℝ) : Sym2 V → Lex (ℝ × ℝ) :=
  Sym2.lift ⟨fun a b => toLex (min (c a) (c b),max (c a) (c b)),
    fun a b => by dsimp; rw [min_comm,max_comm]⟩

lemma key_mk (h : c u ≤ c v) : edgeKey c s(u,v) = toLex (c u,c v) := by
  simp only [edgeKey,Sym2.lift_mk,min_eq_left h,max_eq_right h]

lemma key_exists (c : V → ℝ) (e : Sym2 V) : ∃ u v, c u ≤ c v ∧ e = s(u,v) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases le_total (c a) (c b) with h|h
    · exact ⟨a,b,h,rfl⟩
    · exact ⟨b,a,h,Sym2.eq_swap⟩

lemma key_injective (hc : Function.Injective c) : Function.Injective (edgeKey c) := by
  intro e e' he
  obtain ⟨a,b,hab,rfl⟩ := key_exists c e
  obtain ⟨u,v,huv,rfl⟩ := key_exists c e'
  rw [key_mk hab,key_mk huv] at he
  have h := toLex.injective he
  rw [hc (congrArg Prod.fst h),hc (congrArg Prod.snd h)]

def graph (F : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet ↑F

lemma adj_iff : (graph F).Adj u v ↔ s(u,v) ∈ F ∧ u ≠ v :=
  fromEdgeSet_adj _

lemma graph_mono (h : F ⊆ H) : graph F ≤ graph H :=
  fromEdgeSet_mono h

def Loopless (H : Finset (Sym2 V)) : Prop := ∀ e ∈ H, ¬e.IsDiag

lemma Loopless.subset (hH : Loopless H) (h : F ⊆ H) : Loopless F :=
  fun e he => hH e (h he)

lemma Loopless.edges [Fintype V] (hF : Loopless F) : (graph F).edgeFinset = F := by
  ext e
  rw [mem_edgeFinset,graph,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet,mem_coe]
  exact ⟨And.left,fun he => ⟨he,hF _ he⟩⟩

def higher (c : V → ℝ) (F : Finset (Sym2 V)) (e : Sym2 V) : Finset (Sym2 V) :=
  F.filter (fun a => edgeKey c e < edgeKey c a)

/-- Activity tests the possibility of a path comprising strictly higher edges.
It does not require the tested edge itself to be present. -/
def Active (c : V → ℝ) (F : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  (graph (higher c F e)).Reachable e.out.1 e.out.2

lemma active_iff : Active c F s(u,v) ↔ (graph (higher c F s(u,v))).Reachable u v := by
  unfold Active
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u,v)) with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  · rw [a,b]
    exact ⟨Reachable.symm,Reachable.symm⟩

lemma Active.mono (h : Active c F e) (hs : F ⊆ H) : Active c H e :=
  Reachable.mono (graph_mono (filter_subset_filter _ hs)) h

/-- Host edges that may be toggled without changing connectivity. -/
def activeEdges (c : V → ℝ) (H F : Finset (Sym2 V)) : Finset (Sym2 V) :=
  H.filter (Active c F)

lemma active_mem : e ∈ activeEdges c H F ↔ e ∈ H ∧ Active c F e := mem_filter

def spanning (H : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  H.powerset.filter fun F => (graph F).Connected

lemma spanning_mem : F ∈ spanning H ↔ F ⊆ H ∧ (graph F).Connected := by
  rw [spanning,mem_filter,mem_powerset]

/-- Spanning edge sets with no broken circuit in the given host. -/
def survivors (c : V → ℝ) (H : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  (spanning H).filter (fun F => activeEdges c H F = ∅)

lemma survives_iff : F ∈ survivors c H ↔
    F ⊆ H ∧ (graph F).Connected ∧ ∀ e ∈ H, ¬Active c F e := by
  simp [survivors,spanning_mem,activeEdges,filter_eq_empty_iff,and_assoc]

end
end MayerRatios.Nbc
