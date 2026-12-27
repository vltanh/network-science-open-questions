module

public import DimerLimit.Defs

@[expose] public section

open Finset

namespace DimerLimit.Ladder

def block (h : ℕ) := range (2 * h + 1)

def tip (h : ℕ) (s : Bool) := 2 * h - if s then 0 else 1

def rung (h : ℕ) : Finset ℕ := {tip (h+1) false, tip (h+1) true}

def rail (h : ℕ) (s : Bool) : Finset ℕ := {tip h s, tip (h+1) s}

def stage (h : ℕ) : Edges ℕ := {rung h, rail h false, rail h true}

def graph (h : ℕ) : Edges ℕ := (range h).biUnion stage

noncomputable def activity (a : ℝ) : ℕ → Finset ℕ → ℝ
  | 0, _ => 1
  | h+1, e => if e ⊆ block (h+1) then a * activity a h e else activity a h e

noncomputable def delta (a : ℝ) (h : ℕ) := 1 / ((2 : ℕ) * a * ((2 : ℕ) * h + 1 : ℝ))

end DimerLimit.Ladder
