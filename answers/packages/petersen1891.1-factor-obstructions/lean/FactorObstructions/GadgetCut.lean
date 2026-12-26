module

public import FactorObstructions.Gadget

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

namespace Gadget

variable {Y : Finset (Nodes V E)}

def splitAt {α : Type*} (Y : Finset α) (p q : α) := ¬ (p ∈ Y ↔ q ∈ Y)

noncomputable def part {α : Type*} (Y : Finset α) (p q : α) (a : ℝ) : ℝ :=
  if splitAt Y p q then a else 0

lemma part_nonneg {α : Type*} {a : ℝ} (Y : Finset α) (p q : α) (h : 0 ≤ a) :
    0 ≤ part Y p q a := by unfold part; split <;> simp [h]

noncomputable def fee (G : Graph V E) (x : E → ℝ) (Y : Finset (Nodes V E)) (v : V) :=
  part Y (slot v false) (slot v true) (1 - (∑ e ∈ G.star v, x e) / 2)

noncomputable def wire (G : Graph V E) (x : E → ℝ) (Y : Finset (Nodes V E)) (e : E)
    (b : Bool) :=
  part Y (slot (owner G e b) true) (port e b) (x e / 2) +
  part Y (slot (owner G e b) false) (port e b) (x e / 2)

noncomputable def toll (G : Graph V E) (x : E → ℝ) (Y : Finset (Nodes V E)) (e : E) :=
  part Y (port e false) (port e true) (1 - x e) + (wire G x Y e true + wire G x Y e false)

lemma cut_value (G : Graph V E) (x : E → ℝ) (Y : Finset (Nodes V E)) :
    (∑ a ∈ (lift G).cut Y, mass G x a) =
      (∑ v, fee G x Y v) + ∑ e, toll G x Y e := by
  simp only [cut,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    ← sum_add_distrib]
  rfl

omit [Fintype V] in
lemma fee_nonneg (h : G.Feasible x) (Y : Finset (Nodes V E)) (v : V) :
    0 ≤ fee G x Y v := part_nonneg _ _ _ (by linarith [h.degree v])

omit [Fintype V] in
lemma wire_nonneg (h : G.Feasible x) (Y : Finset (Nodes V E)) (e : E) (b : Bool) :
    0 ≤ wire G x Y e b := by
  have hp : 0 ≤ x e / 2 := by linarith [h.nonneg e]
  exact add_nonneg (part_nonneg _ _ _ hp) (part_nonneg _ _ _ hp)

omit [Fintype V] in
lemma toll_nonneg (h : G.Feasible x) (Y : Finset (Nodes V E)) (e : E) :
    0 ≤ toll G x Y e :=
  add_nonneg (part_nonneg _ _ _ (sub_nonneg.mpr (h.bound _)))
    (add_nonneg (wire_nonneg h _ _ _) (wire_nonneg h _ _ _))

omit [Fintype V] [Fintype E] in
lemma split_wire (hs : splitAt Y (slot v false) (slot v true))
    (x : E → ℝ) {b : Bool} (he : owner G e b = v) : wire G x Y e b = x e / 2 := by
  unfold wire
  rw [he]
  unfold splitAt at hs
  by_cases hv : slot v false ∈ Y <;> by_cases hp : port e b ∈ Y <;>
    simp [part,splitAt,hv,hp] at * <;> simp_all

omit [Fintype V] in
lemma split_toll (hs : splitAt Y (slot v false) (slot v true)) (h : G.Feasible x) (e : E) :
    (if G.hits v e then x e / 2 else 0) ≤ toll G x Y e := by
  split
  · rename_i hh
    have hp := part_nonneg Y (port e false) (port e true) (sub_nonneg.mpr (h.bound e))
    unfold toll
    rcases hh with hl|hr
    · rw [split_wire hs x (e := e) (G := G) (b := false) hl]
      linarith [wire_nonneg h Y e true]
    rw [split_wire hs x (e := e) (G := G) (b := true) hr]
    linarith [wire_nonneg h Y e false]
  exact toll_nonneg h _ _

lemma split_cut (hs : splitAt Y (slot v false) (slot v true)) (h : G.Feasible x) :
    1 ≤ ∑ a ∈ (lift G).cut Y, mass G x a := by
  rw [cut_value]
  have ha := single_le_sum (s := univ) (f := fee G x Y)
    (fun u _ => fee_nonneg h _ u) (mem_univ v)
  have hb := sum_le_sum (s := univ) fun e _ => split_toll hs h e
  unfold fee at ha
  rw [part,ite_eq_left hs] at ha
  rw [← sum_filter] at hb
  simp only [div_eq_mul_inv,← sum_mul] at hb
  unfold fee star
  unfold star at ha
  linarith

end Gadget

end FactorObstructions.Graph
