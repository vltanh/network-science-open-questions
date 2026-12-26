module

public import FactorObstructions.Packing
public import FactorObstructions.Matching

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

namespace Gadget

abbrev Nodes (V E : Type*) := (V × Bool) ⊕ (E × Bool)
abbrev Labels (V E : Type*) := V ⊕ E ⊕ (E × Bool × Bool)

abbrev slot (v : V) (b : Bool) : Nodes V E := Sum.inl (v,b)
abbrev port (e : E) (b : Bool) : Nodes V E := Sum.inr (e,b)

abbrev loop (v : V) : Labels V E := Sum.inl v
abbrev pair (e : E) : Labels V E := Sum.inr (.inl e)
abbrev link (e : E) (b j : Bool) : Labels V E := Sum.inr (.inr (e,b,j))

def owner (G : Graph V E) (e : E) (b : Bool) := if b then G.right e else G.left e

def lift (G : Graph V E) : Graph (Nodes V E) (Labels V E) where
  left := Sum.elim (fun v => slot v false)
    (Sum.elim (fun e => port e false) fun (e,b,j) => slot (owner G e b) j)
  right := Sum.elim (fun v => slot v true)
    (Sum.elim (fun e => port e true) fun (e,b,_) => port e b)

noncomputable def mass (G : Graph V E) (x : E → ℝ) : Labels V E → ℝ :=
  Sum.elim (fun v => 1 - (∑ e ∈ G.star v, x e) / 2)
    (Sum.elim (fun e => 1 - x e) fun (e,_,_) => x e / 2)

variable {X : Labels V E → ℝ} {N : Finset (Labels V E)}

omit [Fintype V] [Fintype E] in
lemma simple (G : Graph V E) : (lift G).Loopless := by
  rintro (v|e|⟨e,b,j⟩) <;> simp [lift,slot,port]

omit [Fintype V] in
lemma nonnegative (h : G.Feasible x) (a : Labels V E) : 0 ≤ mass G x a := by
  rcases a with v|e|⟨e,b,j⟩ <;> simp only [mass,Sum.elim_inl,Sum.elim_inr]
  · linarith [h.degree v]
  · exact sub_nonneg.mpr (h.bound e)
  linarith [h.nonneg e]

omit [Fintype V] [Fintype E] in
lemma hits_loop (G : Graph V E) (v u : V) (j : Bool) :
    (lift G).hits (slot v j) (loop u) ↔ u = v := by
  cases j <;> simp [hits,lift,slot,loop]

omit [Fintype V] [Fintype E] in
lemma hits_pair (G : Graph V E) (a e : E) (b : Bool) :
    (lift G).hits (port e b) (pair a) ↔ a = e := by
  cases b <;> simp [hits,lift,port,pair]

omit [Fintype V] [Fintype E] in
lemma hits_link_slot (G : Graph V E) (e : E) (b k j : Bool) (v : V) :
    (lift G).hits (slot v j) (link e b k) ↔ owner G e b = v ∧ k = j := by
  simp [hits,lift,slot,link,port]

omit [Fintype V] [Fintype E] in
lemma hits_link_port (G : Graph V E) (a e : E) (b i j : Bool) :
    (lift G).hits (port e b) (link a i j) ↔ a = e ∧ i = b := by
  simp [hits,lift,slot,link,port]

lemma port_row (G : Graph V E) (X : Labels V E → ℝ) (e : E) (b : Bool) :
    (∑ a ∈ (lift G).star (port e b), X a) =
      X (pair e) + (X (link e b true) + X (link e b false)) := by
  simp only [star,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  have hn (v : V) : ¬(lift G).hits (port e b) (Sum.inl v) := by
    simp [hits,lift,slot,port]
  simp only [hn, ↓reduceIte, sum_const_zero, zero_add,hits_pair,hits_link_port]
  cases b <;> simp [sum_add_distrib]

lemma slot_row (G : Graph V E) (X : Labels V E → ℝ) (v : V) (j : Bool) :
    (∑ a ∈ (lift G).star (slot v j), X a) = X (loop v) + ∑ e,
      ((if G.right e = v then X (link e true j) else 0) +
       (if G.left e = v then X (link e false j) else 0)) := by
  simp only [star,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  have hn (e : E) : ¬(lift G).hits (slot v j) (Sum.inr (Sum.inl e)) := by
    simp [hits,lift,slot,port]
  simp only [hn, ↓reduceIte, sum_const_zero, zero_add,hits_loop,hits_link_slot]
  cases j <;> simp [owner]

omit [Fintype V] [Fintype E] in
lemma incidences (hg : G.Loopless) (e : E) (v : V) (a : ℝ) :
    (if G.right e = v then a else 0) + (if G.left e = v then a else 0) =
      if G.hits v e then a else 0 := by
  by_cases hl : G.left e = v
  · have hr : G.right e ≠ v := fun h => hg e (hl.trans h.symm)
    simp [hits,hl,hr]
  simp [hits,hl]

lemma rows (hg : G.Loopless) (x : E → ℝ) (v : Nodes V E) :
    ∑ a ∈ (lift G).star v, mass G x a = 1 := by
  rcases v with ⟨v,j⟩|⟨e,b⟩
  · rw [slot_row]
    change 1 - (∑ e ∈ G.star v, x e) / 2 +
      (∑ e, ((if G.right e = v then x e / 2 else 0) +
        (if G.left e = v then x e / 2 else 0))) = 1
    simp only [incidences hg,← sum_filter, star,div_eq_mul_inv,← sum_mul]
    ring
  rw [port_row]
  change 1 - x e + (x e / 2 + x e / 2) = 1
  ring

end Gadget

end FactorObstructions.Graph
