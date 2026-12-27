module

public import MatchingRatio.WitnessCost

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {i j : V} {F : Edges V} {a t m : ℝ}

theorem Model.outer_bound (h : Model G b K) (ne : u ≠ z) (g : Gap G b F a t m)
    (ok : Good G F {u,z} x y i j) :
    ratio G b (markedSet {u,z} x y i j \ {x,y}) * (height G b x * height G b y) ≤
      3 * (Fintype.card V : ℝ)^3 * m * t := by
  have hx := h.h_pos x
  have hy := h.h_pos y
  have hm := hx.trans_le (g.top x)
  have ht := hm.trans_le g.tm
  have large : (1 : ℝ) ≤ (Fintype.card V : ℝ)^3 := one_le_pow₀ (order_pos x)
  have scale : m * t ≤ 3 * (Fintype.card V : ℝ)^3 * m * t := by
    rw [mul_assoc (3 * _)]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have xy := ok.ne
  have ij := ok.diff
  rcases ok.left with ⟨le,ls⟩|⟨le,lf,ls,li⟩ <;>
    rcases ok.right with ⟨re,rs⟩|⟨re,rf,rs,rj⟩
  · simp only [mem_insert,mem_singleton] at ls rs
    rw [show markedSet {u,z} x y i j \ {x,y} = ∅ by ext; simp [markedSet]; grind,h.unit,one_mul]
    exact (mul_le_mul (g.top x) ((g.top y).trans g.tm) hy.le hm.le).trans scale
  · simp only [mem_insert,mem_singleton,not_or] at ls rs rj
    have yj : y ≠ j := by rintro rfl; simpa using h.graph _ re
    have bnd (w : V) : C G b w j * (height G b x * height G b y) ≤ m * t := by
      rw [show C G b w j * (height G b x * height G b y) =
        height G b x * (height G b y * C G b w j) by ring]
      exact mul_le_mul (g.top _) ((mul_le_mul_of_nonneg_left (le_C G b w j) hy.le).trans
        (g.small _ _ re rf)) (mul_nonneg hy.le (h.C_nn _ _)) hm.le
    rcases ls with p|p
    · rw [show markedSet {u,z} x y i j \ {x,y} = {z,j} by ext; simp [markedSet]; grind]
      exact (bnd z).trans scale
    rw [show markedSet {u,z} x y i j \ {x,y} = {u,j} by ext; simp [markedSet]; grind]
    exact (bnd u).trans scale
  · simp only [mem_insert,mem_singleton,not_or] at ls rs li
    have xi : x ≠ i := by rintro rfl; simpa using h.graph _ le
    have bnd (w : V) : C G b w i * (height G b x * height G b y) ≤ m * t := by
      rw [show C G b w i * (height G b x * height G b y) =
        height G b y * (height G b x * C G b w i) by ring]
      exact mul_le_mul (g.top _) ((mul_le_mul_of_nonneg_left (le_C G b w i) hx.le).trans
        (g.small _ _ le lf)) (mul_nonneg hx.le (h.C_nn _ _)) hm.le
    rcases rs with p|p
    · rw [show markedSet {u,z} x y i j \ {x,y} = {z,i} by ext; simp [markedSet]; grind]
      exact (bnd z).trans scale
    rw [show markedSet {u,z} x y i j \ {x,y} = {u,i} by ext; simp [markedSet]; grind]
    exact (bnd u).trans scale
  have xi : x ≠ i := by rintro rfl; simpa using h.graph _ le
  have yj : y ≠ j := by rintro rfl; simpa using h.graph _ re
  have yy := g.small _ _ re rf
  have xx := g.small _ _ le lf
  simp only [mem_insert,mem_singleton,not_or] at ls rs rj li
  by_cases yi : y = i
  · have xj := ok.chord.mp yi
    rw [show markedSet {u,z} x y i j \ {x,y} = {u,z} by ext; simp [markedSet]; grind]
    rw [← yi] at xx
    exact (mul_le_mul (g.cap _ _) xx (mul_nonneg hx.le hy.le) hm.le).trans scale
  have xj := ok.chord.not.mp yi
  rw [show markedSet {u,z} x y i j \ {x,y} = {u,z,i,j} by ext; simp [markedSet]; grind]
  exact h.two_contacts g ok.joined ne rj.1 rj.2 li.1 li.2 ij le re xx yy

end MatchingRatio
