module

public import FiberBound.AxisBalance

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Track

open Triple Lists

/-- Orbit positions for the horizontal permutation. -/
inductive Token
  | hub
  | d0 (d : Bool) | d1 (d : Bool) | d2 (d : Bool) | d3 (d : Bool) | d4 (d : Bool)
  | s0 (d : Bool) | s1 (d : Bool) | s2 (d : Bool) | s3 (d : Bool)
  deriving DecidableEq, Fintype

open Token

def along : Equiv.Perm Token where
  toFun
    | hub => hub
    | d0 d => d1 d
    | d1 d => d2 d
    | d2 d => d3 d
    | d3 d => d4 d
    | d4 d => d0 d
    | s0 d => s1 d
    | s1 d => s2 d
    | s2 d => s3 d
    | s3 d => s0 d
  invFun
    | hub => hub
    | d0 d => d4 d
    | d1 d => d0 d
    | d2 d => d1 d
    | d3 d => d2 d
    | d4 d => d3 d
    | s0 d => s3 d
    | s1 d => s0 d
    | s2 d => s1 d
    | s3 d => s2 d
  left_inv t := by cases t <;> rfl
  right_inv t := by cases t <;> rfl

def across : Equiv.Perm Token where
  toFun
    | hub => d1 true
    | d1 true => s2 true
    | s2 true => s2 false
    | s2 false => d1 false
    | d1 false => hub
    | t => t
  invFun
    | d1 true => hub
    | s2 true => d1 true
    | s2 false => s2 true
    | d1 false => s2 false
    | hub => d1 false
    | t => t
  left_inv t := by cases t <;> first | rfl | (rename_i d; cases d <;> rfl)
  right_inv t := by cases t <;> first | rfl | (rename_i d; cases d <;> rfl)

def act : Words →* Equiv.Perm Token := FreeGroup.lift fun b => if b then across else along

def baseToken : Token → Token
  | d0 d | d1 d | d3 d => d0 d
  | s0 d | s1 d | s3 d => s0 d
  | _ => hub

def stride (q : Token) : Words := if q = hub then horiz else vert true

def offset : Token → Words
  | d1 _ | s1 _ => horiz
  | d3 _ | s3 _ => horiz^3
  | d2 d => horiz * vert d
  | d4 d => horiz^3 * vert d
  | s2 d => vert d * vert d
  | _ => 1

lemma act_h : act horiz = along := FreeGroup.lift_apply_of

lemma act_v : act (vert true) = across := FreeGroup.lift_apply_of

lemma act_back : act (vert false) = across⁻¹ := by
  rw [show vert false = (vert true)⁻¹ from (vert_inv true).symm,map_inv,act_v]

@[simp] lemma act_stride (t : Token) :
    act (stride (baseToken t)) (baseToken t) = baseToken t := by
  cases t <;> simp [baseToken,stride,act_h,act_v] <;> rfl

@[simp] lemma act_offset (t : Token) : act (offset t) (baseToken t) = t := by
  cases t <;> try rename_i d; cases d
  all_goals simp [offset,baseToken,act_h,act_v,act_back]
  all_goals rfl

@[simp] lemma act_repeat (t : Token) (j : ℕ) :
    act (stride (baseToken t)^j) (baseToken t) = baseToken t := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',map_mul,Equiv.Perm.mul_apply,ih,act_stride]

def tokens (q : Token) := univ.filter fun t => baseToken t = q

@[simp] lemma count_all : Fintype.card Token = 19 := by decide

@[simp] lemma count_hub : (tokens hub).card = 7 := by decide

@[simp] lemma count_other : (univ.filter fun t => baseToken t ≠ hub).card = 12 := by decide

end Track

end Axis

end FiberBound
