module

public import FactorObstructions.Hall

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

def LargeCuts (G : Graph V E) (h : ℕ) := ∀ S, (G.cut S).card < h → G.cut S = ∅

variable {k h : ℕ}

omit [Fintype V] in
lemma LargeCuts.bridgeless (hc : G.LargeCuts h) (hh : 3 ≤ h) : G.Bridgeless := by
  intro S hs
  rw [hc S (by omega),card_empty] at hs
  contradiction

omit [Fintype V] in
lemma LargeCuts.relax (hc : G.LargeCuts h) (hn : ∀ e, 0 ≤ x e)
    (hd : ∀ v, ∑ e ∈ G.star v, x e ≤ 2) : G.Relax 2 h x := by
  refine ⟨hn,?_,hd,?_⟩
  · intro e
    have he : e ∈ G.star (G.left e) := mem_star.mpr (.inl rfl)
    exact (single_le_sum (fun a _ => hn a) he).trans (hd _)
  intro S hs A ha ho
  rw [hc S hs] at ha
  have he : A = ∅ := Subset.antisymm ha (empty_subset _)
  simp [he] at ho

variable {I : Type*} [Fintype I]

noncomputable def useCount (a : I → E) (e : E) : ℝ :=
  ∑ i, if a i = e then 1 else 0

omit [Fintype V] [Fintype E] in
lemma useCount.nonnegative (a : I → E) (e : E) : 0 ≤ useCount a e :=
  sum_nonneg fun _ _ => by split <;> simp

omit [Fintype V] in
lemma useCount.total (a : I → E) :
    (∑ e, useCount a e) = (Fintype.card I : ℝ) := by
  unfold useCount
  rw [sum_comm]
  simp

omit [Fintype V] [Fintype E] in
lemma preimage_bound {f : I → V} (hf : Function.Injective f) (v : V) :
    (∑ i, if f i = v then (1 : ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  have hc : (univ.filter fun i => f i = v).card ≤ 1 :=
    card_le_one.mpr fun i hi j hj => hf ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  exact_mod_cast hc

omit [Fintype V] in
lemma useCount.rows {a : I → E} {t f : I → V} (ht : Function.Injective t)
    (hf : Function.Injective f) (ha : ∀ i, (G.left (a i) = t i ∧ G.right (a i) = f i) ∨
      (G.right (a i) = t i ∧ G.left (a i) = f i)) (v : V) :
    (∑ e ∈ G.star v, useCount a e) ≤ 2 := by
  unfold useCount
  rw [sum_comm]
  have he (i) : (∑ e ∈ G.star v, if a i = e then (1 : ℝ) else 0) ≤
      (if t i = v then 1 else 0) + (if f i = v then 1 else 0) := by
    rw [sum_ite_eq]
    have hi : a i ∈ G.star v ↔ t i = v ∨ f i = v := by
      rcases ha i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [mem_star,hits,h₁,h₂,or_comm]
    by_cases h : t i = v <;> by_cases h' : f i = v <;> norm_num [h,h',hi]
  apply (sum_le_sum fun i _ => he i).trans
  rw [sum_add_distrib]
  linarith [preimage_bound ht v,preimage_bound hf v]

theorem DeficiencyCap.relax (hd : G.DeficiencyCap k) (hc : G.LargeCuts h) :
    ∃ y, G.Relax 2 h y ∧ (Fintype.card V : ℝ) ≤ (∑ e, y e) + k := by
  obtain ⟨T,f,a,hr,hf,ha⟩ := hd.witness
  refine ⟨useCount a, hc.relax (useCount.nonnegative _)
    (useCount.rows Subtype.val_injective hf ha),?_⟩
  rw [useCount.total]
  exact_mod_cast hr

end FactorObstructions.Graph
