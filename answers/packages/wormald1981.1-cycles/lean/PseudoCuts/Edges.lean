module

public import PseudoCuts.Basics
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Algebra.Order.Pi

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} {G H : Graph V} {d : V → ℕ}

def unitAt (i x : V) : ℕ := if x = i then 1 else 0

def edge (i j : V) : Graph V := fun x y ↦
  unitAt i x * unitAt j y + unitAt j x * unitAt i y

theorem valid_edge (i j : V) : Valid (edge i j) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ⟨unitAt i x * unitAt j x, ?_⟩⟩ <;>
    unfold edge <;> ring

theorem edge_positive (i j : V) : 0 < edge i j i j := by
  simp [edge, unitAt]

theorem edge_le (h : Valid G) {i j : V} (hp : 0 < G i j) : edge i j ≤ G := by
  intro x y
  have hl : 2 ≤ G i i ∨ i ≠ j := by
    by_cases he : i = j
    · subst j
      obtain ⟨a, ha⟩ := h.2 i
      exact Or.inl (by omega)
    · exact Or.inr he
  have hr : 0 < G j i := h.1 i j ▸ hp
  by_cases a : x = i <;> by_cases b : x = j <;> by_cases c : y = i <;>
    by_cases e : y = j <;> simp [edge, unitAt, a, b, c, e] <;>
      try omega
  all_goals subst_vars; simp_all
  all_goals omega

theorem Valid.add (h : Valid G) (p : Valid H) : Valid (G + H) :=
  ⟨fun i j ↦ congrArg₂ (· + ·) (h.1 i j) (p.1 i j), fun i ↦ (h.2 i).add (p.2 i)⟩

theorem Valid.sub (h : Valid G) (p : Valid H) : Valid (G - H) :=
  ⟨fun i j ↦ congrArg₂ (· - ·) (h.1 i j) (p.1 i j), fun i ↦ by
    obtain ⟨a, ha⟩ := h.2 i
    obtain ⟨b, hb⟩ := p.2 i
    exact ⟨a - b, by change G i i - H i i = _; omega⟩⟩

variable [Fintype V]

@[simp] theorem degree_add (G H : Graph V) : degree (G + H) = degree G + degree H := by
  ext i
  simp [degree, sum_add_distrib]

@[simp] theorem degree_edge (i j : V) : degree (edge i j) = unitAt i + unitAt j := by
  ext x
  simp [degree, edge, sum_add_distrib, unitAt]

@[simp] theorem sum_degree_edge (i j : V) : ∑ x, degree (edge i j) x = 2 := by
  simp [sum_add_distrib, unitAt]

theorem degree_mono (h : H ≤ G) : degree H ≤ degree G :=
  fun i ↦ sum_le_sum fun j _ ↦ h i j

theorem degree_sub (h : H ≤ G) : degree (G - H) = degree G - degree H := by
  rw [← show degree (G - H) + degree H = degree G by
      rw [← degree_add, tsub_add_cancel_of_le h], add_tsub_cancel_right]

theorem residual (h : Valid H) (le : degree H ≤ d)
    (P : Graph V → Prop) [DecidablePred P] :
    #((graphs d).filter fun G ↦ H ≤ G ∧ P (G - H)) =
      #((graphs (d - degree H)).filter P) := by
  refine card_bij (fun G _ ↦ G - H) ?_ ?_ ?_
  · intro G hg
    obtain ⟨hG, le', hp⟩ := mem_filter.mp hg
    obtain ⟨v, e⟩ := mem_graphs.mp hG
    exact mem_filter.mpr ⟨mem_graphs.mpr ⟨v.sub h, by rw [degree_sub le', e]⟩, hp⟩
  · intro A ha B hb e
    exact (tsub_add_cancel_of_le (mem_filter.mp ha).2.1).symm.trans
      ((congrArg (· + H) e).trans (tsub_add_cancel_of_le (mem_filter.mp hb).2.1))
  · intro G hg
    obtain ⟨hm, hp⟩ := mem_filter.mp hg
    obtain ⟨v, e⟩ := mem_graphs.mp hm
    refine ⟨G + H, mem_filter.mpr ⟨mem_graphs.mpr ⟨v.add h, ?_⟩, ?_, ?_⟩,
      add_tsub_cancel_right _ _⟩
    · rw [degree_add, e, tsub_add_cancel_of_le le]
    · exact fun i j ↦ Nat.le_add_left _ _
    · rwa [add_tsub_cancel_right]

theorem count_containing (h : Valid H) (le : degree H ≤ d) :
    #((graphs d).filter fun G ↦ H ≤ G) = #(graphs (d - degree H)) := by
  simpa using residual h le (fun _ ↦ True)

def freq (d : V → ℕ) (i j : V) : ℕ := #((graphs d).filter fun G ↦ 0 < G i j)

theorem freq_eq {i j : V} (h : degree (edge i j) ≤ d) :
    freq d i j = #(graphs (d - degree (edge i j))) := by
  rw [← count_containing (valid_edge i j) h]
  apply congrArg card
  exact filter_congr fun G hg ↦ ⟨edge_le (mem_graphs.mp hg).1,
    fun e ↦ (edge_positive i j).trans_le (e i j)⟩

theorem freq_le {i j : V} : freq d i j ≤ #(graphs d) := card_filter_le _ _

end PseudoCuts
