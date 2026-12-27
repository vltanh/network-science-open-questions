module

public import TreeCounts.Matching
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x : E → ℝ}
  {b : V → ℕ} {e : E} {v : V}

/-- A sufficient set of cut constraints for rounding to exact integral degrees. -/
structure Demands (G : Graph V E) (x : E → ℝ) (b : V → ℕ) : Prop where
  loopless : G.Loopless
  nonneg : ∀ e, 0 ≤ x e
  bounded : ∀ e, x e ≤ 1
  pos : ∀ v, 0 < b v
  degree : ∀ v, ∑ e ∈ G.star v, x e = b v
  parity : Even (∑ v, b v)
  cuts : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
    1 ≤ ∑ e ∈ G.cut S, min (x e) (1-x e)

namespace Slots

abbrev Place (b : V → ℕ) := Σ v, Fin (b v)
abbrev Nodes (b : V → ℕ) (E : Type*) := Place b ⊕ (E × Bool)
abbrev Labels (b : V → ℕ) (E : Type*) := E ⊕ (E × Bool) × Place b

abbrev slot (s : Place b) : Nodes b E := Sum.inl s
abbrev port (e : E) (i : Bool) : Nodes b E := Sum.inr (e,i)
abbrev pair (e : E) : Labels b E := Sum.inl e
abbrev link (e : E) (i : Bool) (s : Place b) : Labels b E := Sum.inr ((e,i),s)

def owner (G : Graph V E) (e : E) (i : Bool) := if i then G.right e else G.left e

def lift (_G : Graph V E) (b : V → ℕ) : Graph (Nodes b E) (Labels b E) where
  left := Sum.elim (fun e => port e false) (fun z => slot z.2)
  right := Sum.elim (fun e => port e true) (fun z => port z.1.1 z.1.2)

noncomputable def arc (G : Graph V E) (x : E → ℝ) (b : V → ℕ) (e : E) (i : Bool)
    (s : Place b) := if owner G e i = s.1 then x e / (b s.1 : ℝ) else 0

noncomputable def mass (G : Graph V E) (x : E → ℝ) (b : V → ℕ) : Labels b E → ℝ :=
  Sum.elim (fun e => 1-x e) fun z => arc G x b z.1.1 z.1.2 z.2

omit [Fintype V] [Fintype E] in
lemma simple (G : Graph V E) (b : V → ℕ) : (lift G b).Loopless := by
  rintro (e|⟨⟨e,i⟩,s⟩) <;> simp [lift,port,slot]

lemma arc_nn (h : G.Demands x b) (e : E) (i : Bool) (s : Place b) :
    0 ≤ arc G x b e i s := by
  unfold arc
  split
  · exact div_nonneg (h.nonneg e) (Nat.cast_nonneg _)
  exact le_rfl

lemma arc_sum (h : G.Demands x b) (e : E) (i : Bool) :
    (∑ s, arc G x b e i s) = x e := by
  simp only [Fintype.sum_sigma,arc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  exact mul_div_cancel₀ _ (by exact_mod_cast (h.pos _).ne')

lemma slot_sum (G : Graph V E) (b : V → ℕ) (Y : Labels b E → ℝ) (s : Place b) :
    (∑ z ∈ (lift G b).star (slot s), Y z) =
      ∑ e, ∑ i, Y (link e i s) := by
  simp [star,hits,lift,port,slot,link,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]

lemma port_sum (G : Graph V E) (b : V → ℕ) (Y : Labels b E → ℝ) (e : E) (i : Bool) :
    (∑ z ∈ (lift G b).star (port e i), Y z) =
      Y (pair e) + ∑ s, Y (link e i s) := by
  cases i <;> simp [star,hits,lift,port,slot,pair,link,sum_filter,Fintype.sum_sum_type,
    Fintype.sum_prod_type,sum_ite_irrel]

omit [Fintype V] [Fintype E] in
lemma owners (g : G.Loopless) (v : V) (e : E) (t : ℝ) :
    (∑ i, if owner G e i = v then t else 0) = if G.hits v e then t else 0 := by
  by_cases hl : G.left e = v <;> by_cases hr : G.right e = v
  · exact (g e (hl.trans hr.symm)).elim
  all_goals simp [owner,hits,hl,hr]

lemma slot_mass (h : G.Demands x b) (s : Place b) :
    ∑ e, ∑ i, arc G x b e i s = 1 := by
  simp only [arc,owners h.loopless,← sum_filter,div_eq_mul_inv,← sum_mul]
  rw [show (∑ e ∈ univ.filter (G.hits s.1), x e) = b s.1 from h.degree s.1]
  exact mul_inv_cancel₀ (by exact_mod_cast (h.pos _).ne')

lemma mass_sum (h : G.Demands x b) (v : Nodes b E) :
    ∑ a ∈ (lift G b).star v, mass G x b a = 1 := by
  rcases v with s|⟨e,i⟩
  · rw [slot_sum]
    exact slot_mass h _
  rw [port_sum]
  change 1 - x e + (∑ s, arc G x b e i s) = 1
  rw [arc_sum h,sub_add_cancel]

end Slots

end TreeCounts.Graph
