module

public import TuranTriples.Goodman
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace TuranTriples

open Finset

/-- Repeated groups of vertices. The group identifier is the residue. -/
structure Layout where
  reps : Fin 3 → ℕ
  cells : Fin 3 → Fin 11 → ℕ

def basic (i : ℕ) : ℕ := if i < 11 then 1 else 0

theorem basic_small : ∀ i : Colour, i.val ≥ 11 → basic i = 0 := by decide +kernel

namespace Layout

variable (L : Layout)

abbrev Group := Σ g : Fin 3, Fin (L.reps g)
abbrev Vertex := Σ u : L.Group, Σ i : Fin 11, Fin (L.cells u.1 i)

noncomputable def label (x : L.Vertex) : Label basic (Fintype.card L.Group) :=
  ⟨⟨x.2.1.val,by have := x.2.1.isLt; omega⟩,
   ⟨⟨0,by simp [basic,x.2.1.isLt]⟩, Fintype.equivFin L.Group x.1⟩⟩

def number (i : Fin 11) : ℤ := ∑ g, (L.reps g : ℤ) * L.cells g i

theorem by_group (h : Fin 3 → Fin 11 → ℤ) :
    (∑ x : L.Vertex, h x.1.1 x.2.1) =
      ∑ g, (L.reps g : ℤ) * ∑ i, (L.cells g i : ℤ) * h g i := by
  simp only [Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem by_class (h : Fin 11 → ℤ) :
    (∑ x : L.Vertex, h x.2.1) = ∑ i, L.number i * h i := by
  rw [L.by_group (fun _ i => h i)]
  simp only [number,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem within (u : L.Group) (h : Fin 11 → ℤ) :
    (∑ x : L.Vertex, if u = x.1 then h x.2.1 else 0) =
      ∑ i, (L.cells u.1 i : ℤ) * h i := by
  rw [Fintype.sum_sigma]
  simp only [sum_ite_irrel,sum_const_zero]
  rw [sum_ite_eq, ite_eq_left (mem_univ _), Fintype.sum_sigma]
  simp

theorem spike_size (i : Fin 11) :
    (∑ x : L.Vertex, spike L.label i x) = L.number i := by
  have he (x : L.Vertex) : spike L.label i x = if x.2.1 = i then 1 else 0 := by
    simp [spike,label,mark,Fin.val_inj]
  simp_rw [he]
  rw [L.by_class (fun j => if j = i then 1 else 0)]
  simp

theorem order :
    (Fintype.card L.Vertex : ℤ) = ∑ i, L.number i := by
  simpa using L.by_class (fun _ => 1)

theorem paint_split (x y : L.Vertex) :
    mark (paint L.label x y) =
      mark (red x.2.1 y.2.1 true) -
      (if x.1 = y.1 then mark (free x.2.1 y.2.1) else 0) +
      (if x = y then 1 - mark (red x.2.1 x.2.1 true) else 0) := by
  by_cases h : x = y
  · subst y
    have hh : free x.2.1 x.2.1 = false :=
      (show ∀ i : Fin 11, free i i = false from by decide) x.2.1
    rw [paint_self, hh]
    simp [mark]
  have hv : (Fintype.equivFin L.Group x.1 != Fintype.equivFin L.Group y.1) =
      !(decide (x.1 = y.1)) := by
    by_cases hu : x.1 = y.1
    · simp [hu]
    · rw [bne_iff_ne.mpr ((Fintype.equivFin L.Group).injective.ne hu)]
      simp [hu]
  rw [ite_eq_right h]
  simp only [paint, h, decide_false, Bool.false_or, label, hv]
  have hm : ∀ i j : Fin 11, ∀ p : Bool,
      mark (red i j (!p)) =
      mark (red i j true) - (if p then mark (free i j) else 0) := by decide +kernel
  simpa using hm x.2.1 y.2.1 (decide (x.1 = y.1))

def rowTotal (g : Fin 3) (i : Fin 11) : ℤ :=
  (∑ j, L.number j * mark (red i j true)) -
    (∑ j, (L.cells g j : ℤ) * mark (free i j)) +
    (1 - mark (red i i true))

theorem degree_row (x : L.Vertex) : degree L.label x = L.rowTotal x.1.1 x.2.1 := by
  unfold degree
  simp_rw [L.paint_split]
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _),
    L.by_class (fun j => mark (red x.2.1 j true)), L.within x.1 (fun j => mark (free x.2.1 j))]
  rfl

def eval (t e : ℤ) : ℤ :=
  2 * L.number 0 * L.number 1 * L.number 2 -
    ∑ g, (L.reps g : ℤ) * ∑ i, (L.cells g i : ℤ) * cost t e (L.rowTotal g i)

theorem as_score (t e : ℤ) : score L.label t e = L.eval t e := by
  unfold score eval
  simp_rw [L.degree_row]
  rw [L.by_group (fun g i => cost t e (L.rowTotal g i))]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (2 * ·) (L.spike_size 0))
      (L.spike_size 1)) (L.spike_size 2)) rfl

end Layout
end TuranTriples
