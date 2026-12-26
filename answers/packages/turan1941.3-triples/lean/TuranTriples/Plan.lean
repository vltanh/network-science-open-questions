module

public import TuranTriples.Rows

@[expose] public section

namespace TuranTriples

open Finset

/-- The plain group contains the vertices outside the variable pair groups.
The p heavy groups contain j vertices of Y₁ and h of Q apiece. The v
light groups contain j vertices of Y₁ and w of Q apiece. -/
structure Plan where
  x : ℤ
  y : ℤ
  a : ℤ
  s : ℤ
  l : ℤ
  g : ℤ
  j : ℤ
  p : ℤ
  h : ℤ
  v : ℤ
  w : ℤ

namespace Plan

variable (P : Plan)

def valid : Prop :=
  0 ≤ P.x ∧ 0 ≤ P.y ∧ 0 ≤ P.a ∧ 0 ≤ P.s ∧ 0 ≤ P.l ∧ 0 ≤ P.g ∧
    0 ≤ P.j ∧ 0 ≤ P.p ∧ 0 ≤ P.h ∧ 0 ≤ P.v ∧ 0 ≤ P.w

def layout : Layout where
  reps := ![1,P.p.toNat,P.v.toNat]
  cells := ![
    ![P.x.toNat,P.y.toNat,P.y.toNat,P.a.toNat,0,0,P.s.toNat,P.l.toNat,
      P.g.toNat,P.l.toNat,P.g.toNat],
    ![0,0,0,P.j.toNat,0,P.h.toNat,0,0,0,0,0],
    ![0,0,0,P.j.toNat,0,P.w.toNat,0,0,0,0,0]]

def A : ℤ := P.a + (P.p+P.v)*P.j
def Q : ℤ := P.p*P.h + P.v*P.w

def size : ℤ := P.x+2*P.y+P.A+P.Q+P.s+2*P.l+2*P.g

def weights : Fin 11 → ℤ := ![P.x,P.y,P.y,P.A,0,P.Q,P.s,P.l,P.g,P.l,P.g]

theorem numbers (hv : P.valid) : P.layout.number = P.weights := by
  obtain ⟨hx,hy,ha,hs,hl,hg,hj,hp,hh,hv,hw⟩ := hv
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 :=
    (show ∀ i : Fin 11, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 from by decide) i
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Layout.number,Fin.sum_univ_three,layout,weights,A,Q,
      Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg ha,
      Int.toNat_of_nonneg hs, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hg,
      Int.toNat_of_nonneg hj, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hh,
      Int.toNat_of_nonneg hv, Int.toNat_of_nonneg hw]
  ring

theorem order (hv : P.valid) : (Fintype.card P.layout.Vertex : ℤ) = P.size := by
  rw [Layout.order,P.numbers hv]
  simp [size,weights,Fin.sum_univ_succ]
  ring

def estimate (t e : ℤ) : ℤ :=
  let X := P.x+2*P.y+P.A+2*P.g
  let X' := P.x+2*P.y+P.Q+P.s+P.l+P.g
  let Y := P.x+P.A+P.Q
  let S := 2*P.y+P.s+2*P.l+2*P.g
  let Q' := 2*P.y+P.A+P.Q+2*P.l+2*P.g-P.j
  let Y' := P.y+P.Q+P.s+P.l+2*P.g
  let Z := P.x+P.y+P.Q+P.s+2*P.l+1
  2*P.x*P.y*P.y -
    (P.x*cost t e X + 2*P.y*cost t e X' + P.a*cost t e Y + P.s*cost t e S +
      2*P.l*cost t e Y' + 2*P.g*cost t e Z +
      P.p*(P.j*cost t e (Y-P.h) + P.h*cost t e Q') +
      P.v*(P.j*cost t e (Y-P.w) + P.w*cost t e Q'))


set_option maxHeartbeats 1800000 in
theorem value (hv : P.valid) (t e : ℤ) :
    P.layout.eval t e = P.estimate t e := by
  unfold Layout.eval
  rw [P.numbers hv, Fin.sum_univ_three]
  simp_rw [Layout.rowTotal,P.numbers hv]
  obtain ⟨hx,hy,ha,hs,hl,hg,hj,hp,hh,hv,hw⟩ := hv
  simp [estimate,weights,layout,Fin.sum_univ_succ,
    Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg ha,
    Int.toNat_of_nonneg hs, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hg,
    Int.toNat_of_nonneg hj, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hh,
    Int.toNat_of_nonneg hv, Int.toNat_of_nonneg hw,mark,red,row,free,Nat.testBit_eq_decide_div_mod_eq]
  ring_nf


theorem bound {t e : ℕ} {s : ℤ} (hv : P.valid)
    (hn : P.size = 2*(t : ℤ)+e) (hs : s ≤ P.estimate t e) : Bonus t e s := by
  apply score_bound P.layout.label basic_small
  · have hp := (P.order hv).trans hn
    exact_mod_cast hp
  · rw [P.layout.as_score,P.value hv]
    exact hs

end Plan
end TuranTriples
