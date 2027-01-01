module

public import Pendant.Proposal
public import Pendant.High

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant.FiniteChain

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def adjacent (i : V) : Finset V := univ.filter (G.Adj i)

lemma vertex_proposals (hd : ∀ i, 1 ≤ (G.degree i:ℝ)) :
    Proposals univ (adjacent G) (fun _ j => j) (fun i => (G.degree i:ℝ)) (walkStep G) := by
  refine ⟨?_,fun i _ => hd i,fun _ _ _ _ => mem_univ _,?_,?_⟩
  · intro i _
    rw [degree_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  · intro f i
    simp only [walkStep,adjacent,sum_filter]
  · intro F
    simp only [flux,adjacent,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [show G.Adj j i ↔ G.Adj i j from ⟨fun h => h.symm,fun h => h.symm⟩]

lemma vertex_form (g : V → ℝ) :
    vertexEnergy G g = jumpEnergy univ (adjacent G) (fun _ j => j) g := by
  simp only [vertexEnergy,jumpEnergy,flux,adjacent,sum_filter]

variable [DecidableEq V]

def offers (A : Finset V) := (A ×ˢ univ).filter fun p => G.Adj p.1 p.2

def attempt (A : Finset V) (p : V × V) := exchange p.1 p.2 A

omit [DecidableEq V] in
lemma by_source (A : Finset V) (F : V × V → ℝ) :
    (∑ p ∈ offers G A, F p) = ∑ i ∈ A, ∑ j, if G.Adj i j then F (i,j) else 0 := by
  rw [offers,sum_filter,sum_product]

lemma offer_count (A : Finset V) : ((offers G A).card:ℝ) = occupiedDegree G A := by
  have h := by_source G A (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simpa only [occupiedDegree, degree_sum] using h

lemma layer_flux (r : ℕ) (F : Finset V → Finset V → ℝ) :
    flux (layer V r) (offers G) attempt F =
    ∑ i, ∑ j, if G.Adj i j then ∑ A ∈ (layer V r).filter (i ∈ ·), F A (exchange i j A)
      else 0 := by
  have e (A : Finset V) :
      (∑ p ∈ offers G A, F A (attempt A p)) =
      ∑ i, ∑ j, if G.Adj i j then (if i ∈ A then F A (exchange i j A) else 0) else 0 := by
    rw [by_source,← Fintype.sum_ite_mem A]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simp only [hi,↓reduceIte,attempt]
    · simp [hi]
  simp only [flux,e]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> simp [h,sum_filter]

private lemma switch (r : ℕ) (F : Finset V → Finset V → ℝ) (i j : V) :
    (∑ A ∈ (layer V r).filter (i ∈ ·), F A (exchange i j A)) =
    ∑ A ∈ (layer V r).filter (j ∈ ·), F (exchange j i A) A := by
  have h (x y) (A : Finset V) (ha : A ∈ (layer V r).filter (x ∈ ·)) :
      exchange x y A ∈ (layer V r).filter (y ∈ ·) ∧ exchange y x (exchange x y A) = A := by
    obtain ⟨hA,hx⟩ := mem_filter.mp ha
    obtain ⟨hy,hc,he⟩ := exchange_mem x y A hx
    exact ⟨mem_filter.mpr ⟨mem_layer.mpr (hc.trans (mem_layer.mp hA)),hy⟩,he⟩
  exact sum_nbij' (exchange i j) (exchange j i) (fun A ha => (h i j A ha).1)
    (fun A ha => (h j i A ha).1) (fun A ha => (h i j A ha).2)
    (fun A ha => (h j i A ha).2) (fun A ha => by rw [(h i j A ha).2])

lemma edge_proposals (r : ℕ) (hr : 0 < r) (hd : ∀ i, 1 ≤ (G.degree i:ℝ)) :
    Proposals (layer V r) (offers G) attempt (occupiedDegree G) (exclusionStep G) := by
  refine ⟨fun A _ => offer_count G A,?_,?_,?_,?_⟩
  · intro A hA
    have h : (1:ℝ) ≤ A.card := by exact_mod_cast show 1 ≤ A.card by rw [mem_layer.mp hA]; omega
    apply h.trans
    calc
      _ = ∑ _ ∈ A, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => hd i
  · rintro A hA ⟨i,j⟩ hp
    have hi := (mem_product.mp (mem_filter.mp hp).1).1
    exact mem_layer.mpr ((exchange_mem i j A hi).2.1.trans (mem_layer.mp hA))
  · intro f A
    rw [by_source]
    rfl
  · intro F
    rw [layer_flux,layer_flux,sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj j i
    · simpa only [h,h.symm,↓reduceIte] using switch r F j i
    simp [h,show ¬G.Adj i j from fun t => h t.symm]

lemma edge_form (r : ℕ) (f : Finset V → ℝ) :
    exclusionEnergy G r f = jumpEnergy (layer V r) (offers G) attempt f := by
  rw [jumpEnergy,layer_flux,exclusionEnergy]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  · simp only [moveEnergy,sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi,hj,exchange]
  rfl

end Pendant.FiniteChain
