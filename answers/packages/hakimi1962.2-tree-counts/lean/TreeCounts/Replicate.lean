module

public import TreeCounts.DemandRound
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x : E → ℝ}
  {b : V → ℕ} {e : E} {v : V}

structure Target (G : Graph V E) (x : E → ℝ) (d : V → ℕ) : Prop where
  loopless : G.Loopless
  x_pos : ∀ e, 0 < x e
  d_pos : ∀ v, 0 < d v
  degree : ∀ v, ∑ e ∈ G.star v, x e = d v
  even : Even (∑ v, d v)
  cuts : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 1 ≤ ∑ e ∈ G.cut S, x e

namespace Bundle

noncomputable def low (a : ℝ) := ⌊a⌋₊ - 1
noncomputable def high (a : ℝ) := ⌊a⌋₊ + 2
noncomputable def slots (a : ℝ) := high a - low a
noncomputable def fill (a : ℝ) := (a - low a) / slots a

lemma low_lt {a : ℝ} (h : 0 < a) : (low a : ℝ) < a := by
  unfold low
  by_cases ha : 1 ≤ ⌊a⌋₊
  · rw [Nat.cast_sub ha]
    push_cast
    linarith [Nat.floor_le h.le]
  rw [Nat.sub_eq_zero_of_le (lt_of_not_ge ha).le,Nat.cast_zero]
  exact h

lemma high_bounds (a : ℝ) (h : 0 < a) :
    a + 1 ≤ (high a : ℝ) ∧ (high a : ℝ) ≤ a + 2 := by
  unfold high
  push_cast
  constructor <;> linarith [Nat.lt_floor_add_one a,Nat.floor_le h.le]

lemma slots_pos (a : ℝ) : 0 < slots a := by unfold slots low high; omega

lemma slots_cast (a : ℝ) : (slots a : ℝ) = high a - (low a : ℝ) :=
  Nat.cast_sub (by unfold low high; omega)

lemma fill_pos {a : ℝ} (h : 0 < a) : 0 < fill a :=
  div_pos (sub_pos.mpr (low_lt h)) (by exact_mod_cast slots_pos _)

lemma fill_le {a : ℝ} (h : 0 < a) : fill a ≤ 1 := by
  rw [fill,div_le_iff₀ (by exact_mod_cast slots_pos a),slots_cast]
  linarith [(high_bounds a h).1]

lemma mass (a : ℝ) : slots a * fill a = a - low a :=
  mul_div_cancel₀ _ (by exact_mod_cast (slots_pos _).ne')

lemma fee (a : ℝ) (ha : 0 < a) :
    min 1 a ≤ slots a * min (fill a) (1-fill a) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _),mul_sub,mul_one,mass,slots_cast]
  refine le_min ?_ ((min_le_left _ _).trans (by linarith [(high_bounds a ha).1]))
  by_cases h : 1 ≤ ⌊a⌋₊
  · apply (min_le_left _ _).trans
    rw [low,Nat.cast_sub h]
    push_cast
    linarith [Nat.floor_le ha.le]
  rw [low,Nat.sub_eq_zero_of_le (lt_of_not_ge h).le,Nat.cast_zero,sub_zero]
  exact min_le_right _ _

abbrev Copies (x : E → ℝ) := Σ e, Fin (slots (x e))

def graph (G : Graph V E) (x : E → ℝ) : Graph V (Copies x) where
  left a := G.left a.1
  right a := G.right a.1

noncomputable def value (x : E → ℝ) (a : Copies x) := fill (x a.1)

noncomputable def compress (x : E → ℝ) (y : Copies x → ℝ) (e : E) :=
  ∑ j, y ⟨e,j⟩

omit [Fintype V] in
lemma aggregate (G : Graph V E) (x : E → ℝ) (y : Copies x → ℝ) (v : V) :
    ∑ a ∈ (graph G x).star v, y a = ∑ e ∈ G.star v, compress x y e := by
  rw [star,sum_filter,Fintype.sum_sigma,star,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  change (∑ j : Fin (slots (x e)), if G.hits v e then y ⟨e,j⟩ else 0) = _
  rw [sum_ite_irrel,sum_const_zero]
  rfl

omit [Fintype E] in
lemma full (x : E → ℝ) (e : E) : compress x (value x) e = x e - low (x e) := by
  simp [compress,value,mass]

end Bundle

end TreeCounts.Graph
