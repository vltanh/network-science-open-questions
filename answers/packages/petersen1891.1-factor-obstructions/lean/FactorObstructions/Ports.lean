module

public import FactorObstructions.GadgetCut

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

namespace Gadget

variable {Y : Finset (Nodes V E)}

def Together (Y : Finset (Nodes V E)) := ∀ v, slot v true ∈ Y ↔ slot v false ∈ Y

noncomputable def core (Y : Finset (Nodes V E)) : Finset V :=
  univ.filter fun v => slot v false ∈ Y

noncomputable def loose (Y : Finset (Nodes V E)) : Finset E :=
  univ.filter fun e => splitAt Y (port e false) (port e true)

omit [Fintype V] in
lemma mem_loose : e ∈ loose Y ↔ splitAt Y (port e false) (port e true) := by
  simp [loose]

omit [Fintype E] in
lemma mem_core : v ∈ core Y ↔ slot v false ∈ Y := by simp [core]

lemma odd_loose (ht : Together Y) (ho : Odd Y.card) : Odd (loose Y).card := by
  have eq : Y.card = ∑ a, if a ∈ Y then 1 else 0 := by
    simp [sum_ite_mem]
  rw [eq, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at ho
  have hv (v : V) : (∑ b, if slot v b ∈ Y then 1 else 0) =
      2 * (if slot v false ∈ Y then 1 else 0 : ℕ) := by
    simp only [Fintype.sum_bool,ht v]
    split <;> decide
  have he (e : E) : (∑ b, if port e b ∈ Y then 1 else 0) =
      2 * (if port e false ∈ Y ∧ port e true ∈ Y then 1 else 0 : ℕ) +
        (if splitAt Y (port e false) (port e true) then 1 else 0) := by
    rw [Fintype.sum_bool]
    by_cases h : port e false ∈ Y <;> by_cases h' : port e true ∈ Y <;>
      simp [h,h',splitAt]
  change Odd ((∑ v : V, ∑ b, if slot v b ∈ Y then 1 else 0) +
    ∑ e : E, ∑ b, if port e b ∈ Y then 1 else 0) at ho
  simp only [hv,he,sum_add_distrib,← mul_sum] at ho
  have hc : (loose Y).card =
      ∑ e, if splitAt Y (port e false) (port e true) then 1 else 0 := by
    simp [loose,sum_boole]
  rw [← hc,Nat.odd_iff] at ho
  rw [Nat.odd_iff]
  omega

omit [Fintype V] [Fintype E] in
lemma together_wire (ht : Together Y) (x : E → ℝ) (G : Graph V E) (e : E) (b : Bool) :
    wire G x Y e b =
      if splitAt Y (slot (owner G e b) false) (port e b) then x e else 0 := by
  simp only [wire,part,splitAt,ht _]
  by_cases hn : slot (owner G e b) false ∈ Y ↔ port e b ∈ Y <;>
    simp [hn]

lemma bad_pair (ht : Together Y) (x : E → ℝ) (he : e ∈ loose Y)
    (hn : ¬G.crosses (core Y) e) : toll G x Y e = 1 := by
  unfold toll
  rw [part,ite_eq_left (mem_loose.mp he),together_wire ht,together_wire ht]
  have hs := mem_loose.mp he
  unfold splitAt at hs
  simp only [crosses,mem_core,not_not] at hn
  simp only [owner,↓reduceIte,Bool.false_eq_true,splitAt,hn]
  by_cases hp : port e false ∈ Y <;> by_cases hv : slot (G.right e) false ∈ Y <;>
    simp [hp] at hs <;> simp [hp,hv,hs]

lemma on_cut (ht : Together Y) (h : G.Feasible x) (he : e ∈ G.cut (core Y)) :
    (if e ∈ loose Y then 1 - x e else x e) ≤ toll G x Y e := by
  by_cases ha : e ∈ loose Y
  · rw [ite_eq_left ha,toll,part,ite_eq_left (mem_loose.mp ha)]
    linarith [wire_nonneg h Y e false,wire_nonneg h Y e true]
  have hc := mem_cut.mp he
  simp only [crosses,mem_core] at hc
  rw [ite_eq_right ha,toll,part,ite_eq_right (mt mem_loose.mpr ha),
    together_wire ht,together_wire ht]
  simp only [mem_loose,splitAt,not_not] at ha
  simp only [owner,↓reduceIte,Bool.false_eq_true,splitAt,ha]
  by_cases hv : slot (G.left e) false ∈ Y <;> by_cases hp : port e true ∈ Y <;>
    simp [hv] at hc <;> simp [hv,hp,hc]

lemma together_cut (ht : Together Y) (h : G.Feasible x) (ho : Odd Y.card) :
    1 ≤ ∑ a ∈ (lift G).cut Y, mass G x a := by
  rw [cut_value]
  have hn := sum_nonneg (s := univ) fun v _ => fee_nonneg h Y v
  apply le_add_of_nonneg_of_le hn
  by_cases hs : loose Y ⊆ G.cut (core Y)
  · apply (h.valid _ _ hs (odd_loose ht ho)).trans
    apply (sum_le_sum (s := G.cut (core Y)) fun _ he => on_cut ht h he).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => toll_nonneg h _ _
  obtain ⟨e, he, hn⟩ := not_subset.mp hs
  rw [← bad_pair ht x he (mt mem_cut.mpr hn)]
  exact single_le_sum (f := toll G x Y) (fun _ _ => toll_nonneg h _ _) (mem_univ _)

theorem fractional (hg : G.Loopless) (h : G.Feasible x) :
    (lift G).Fractional (mass G x) := by
  refine ⟨nonnegative h, fun _ _ => simple G _, rows hg x, ?_⟩
  intro Y ho
  by_cases ht : Together Y
  · exact together_cut ht h ho
  unfold Together at ht
  obtain ⟨v,hv⟩ := not_forall.mp ht
  exact split_cut (v := v) (fun hh => hv hh.symm) h

end Gadget

end FactorObstructions.Graph
