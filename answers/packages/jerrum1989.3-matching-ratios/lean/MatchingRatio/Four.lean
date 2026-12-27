module

public import MatchingRatio.Mark

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

theorem Model.four (h : Model G b K)
    (uv : u ≠ v) (ux : u ≠ x) (uy : u ≠ y)
    (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) :
    ratio G b {u,v,x,y} ≤ C G b u v * C G b x y + C G b u x * C G b v y +
      C G b u y * C G b v x := by
  have a := h.pairing (A := {u,v,x,y}) (B := ∅) (x := u) (by simp) (by simp)
  have e : ({u,v,x,y} : Finset V).erase u = {v,x,y} := by
    simp [uv,ux,uy]
  rw [h.unit,mul_one,union_empty,e,sum_insert (by simp [vx,vy]),sum_insert (by simp [xy]),
    sum_singleton] at a
  have d1 : toggle {u,v,x,y} {u,v} = {x,y} := by ext; simp [toggle]; grind
  have d2 : toggle {u,v,x,y} {u,x} = {v,y} := by ext; simp [toggle]; grind
  have d3 : toggle {u,v,x,y} {u,y} = {v,x} := by ext; simp [toggle]; grind
  have emp (D : Finset V) : toggle ∅ D = D := by simp [toggle]
  rw [d1,d2,d3,emp,emp,emp] at a
  exact a.trans_eq (by unfold C; ring)

theorem Model.cross (h : Model G b K)
    (uv : u ≠ v) (ux : u ≠ x) (uy : u ≠ y)
    (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) :
    C G b u v * C G b x y ≤ ratio G b {u,v,x,y} + C G b u x * C G b v y +
      C G b u y * C G b v x := by
  have a := h.pairing (A := {u,v}) (B := {x,y}) (x := u)
    (by simp [ux.symm,uy.symm,vx.symm,vy.symm]) (by simp)
  have e : (({u,v} : Finset V) ∪ {x,y}).erase u = {v,x,y} := by
    ext; simp; grind
  rw [e,sum_insert (by simp [vx,vy]),sum_insert (by simp [xy]),sum_singleton] at a
  have d1 : toggle {u,v} {u,v} = ∅ := by simp [toggle]
  have d2 : toggle {u,v} {u,x} = {v,x} := by ext; simp [toggle]; grind
  have d3 : toggle {u,v} {u,y} = {v,y} := by ext; simp [toggle]; grind
  have d4 : toggle {x,y} {u,v} = {u,v,x,y} := by ext; simp [toggle]; grind
  have d5 : toggle {x,y} {u,x} = {u,y} := by ext; simp [toggle]; grind
  have d6 : toggle {x,y} {u,y} = {u,x} := by ext; simp [toggle]; grind
  rw [d1,d2,d3,d4,d5,d6,h.unit] at a
  apply le_trans a
  exact le_of_eq (by unfold C; ring)

end MatchingRatio
