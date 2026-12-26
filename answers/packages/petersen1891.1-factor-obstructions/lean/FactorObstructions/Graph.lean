module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions

/-- Edges have labels so several edges may join one pair of vertices. -/
structure Graph (V E : Type*) where
  left : E → V
  right : E → V

variable {V E : Type*}

namespace Graph

def Loopless (G : Graph V E) := ∀ e, G.left e ≠ G.right e

def hits (G : Graph V E) (v : V) (e : E) := G.left e = v ∨ G.right e = v

def crosses (G : Graph V E) (S : Finset V) (e : E) :=
  ¬ (G.left e ∈ S ↔ G.right e ∈ S)

variable [Fintype E]

noncomputable def star (G : Graph V E) (v : V) := univ.filter (G.hits v)

noncomputable def cut (G : Graph V E) (S : Finset V) := univ.filter (G.crosses S)

noncomputable def weight (w : E → ℝ) (x : E → ℝ) := ∑ e, w e * x e

/-- A perfect matching supported on the positive coordinates of x. -/
structure Matching (G : Graph V E) (x : E → ℝ) (M : Finset E) : Prop where
  positive : ∀ e ∈ M, 0 < x e
  covers : ∀ v, ∃! e, e ∈ M ∧ G.hits v e

/-- Fractional perfect matching with the odd cut inequalities.
Contractions may create loops of weight zero. -/
structure Fractional (G : Graph V E) (x : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  clean : ∀ e, 0 < x e → G.left e ≠ G.right e
  degree : ∀ v, ∑ e ∈ G.star v, x e = 1
  oddCut : ∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.cut S, x e

def Integral (G : Graph V E) (x : E → ℝ) :=
  ∀ w : E → ℝ, ∃ M, G.Matching x M ∧ weight w x ≤ ∑ e ∈ M, w e

variable {G : Graph V E} {x : E → ℝ} {v : V} {e : E} {S : Finset V} {M : Finset E}

lemma mem_star : e ∈ G.star v ↔ G.hits v e := by simp [star]

lemma mem_cut : e ∈ G.cut S ↔ G.crosses S e := by simp [cut]

lemma Fractional.bound (h : G.Fractional x) (e : E) : x e ≤ 1 := by
  have hm : e ∈ G.star (G.left e) := mem_star.mpr (.inl rfl)
  exact le_trans (single_le_sum (f := x) (fun a _ => h.nonneg a) hm) (h.degree _).le

omit [Fintype E] in
lemma Matching.hits_unique (m : G.Matching x M) {a b : E}
    (ha : a ∈ M) (hb : b ∈ M) (hu : G.hits v a) (hv : G.hits v b) : a = b :=
  (m.covers v).unique ⟨ha, hu⟩ ⟨hb, hv⟩

lemma Matching.degree (m : G.Matching x M) (v : V) : (M ∩ G.star v).card = 1 := by
  obtain ⟨e, ⟨he, hv⟩, hu⟩ := m.covers v
  refine card_eq_one.mpr ⟨e, ?_⟩
  ext a
  rw [mem_inter, mem_star, mem_singleton]
  exact ⟨hu _, fun h => by rw [h]; exact ⟨he, hv⟩⟩

variable [Fintype V]

lemma complement (G : Graph V E) (S : Finset V) : G.cut Sᶜ = G.cut S := by
  ext e
  simp [mem_cut, crosses, not_iff_not]

lemma Fractional.even (h : G.Fractional x) : Even (Fintype.card V) := by
  by_contra hn
  have ho : Odd (univ : Finset V).card := by rw [card_univ]; exact Nat.not_even_iff_odd.mp hn
  have := h.oddCut _ ho
  have hc : G.cut univ = ∅ := by ext; simp [mem_cut, crosses]
  simp [hc] at this
  linarith

end Graph

end FactorObstructions
