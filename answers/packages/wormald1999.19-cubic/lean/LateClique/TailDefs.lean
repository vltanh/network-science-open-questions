module

public import LateClique.Process

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN TERMINAL DEFINITIONS
namespace LateClique

variable {k : ℕ}

/-- Each edge is represented once, with its smaller endpoint first. -/
abbrev EdgeSet (k : ℕ) := Finset (Fin k × Fin k)

def star (E : EdgeSet k) (v : Fin k) := E.filter fun p => v = p.1 ∨ v = p.2

def Target (d : ℕ) (E : EdgeSet k) : Prop :=
  (∀ p ∈ E, p.1 < p.2) ∧ ∀ v, #(star E v) = d

def fullSet (k : ℕ) : EdgeSet k := univ.filter fun p => p.1 < p.2

def support (U : EdgeSet k) : Finset (Fin k) := univ.filter fun v => (star U v).Nonempty

/-- Missing target edges and forbidden internal edges between active vertices. -/
def insidePairs (E U : EdgeSet k) : EdgeSet k :=
  (support U ×ˢ support U).filter fun p => p.1 < p.2 ∧ p ∉ E \ U

def outsidePairs (j : ℕ) : ℝ := (j:ℝ) * ((2:ℕ)*(j:ℝ)-1)

def pairCount (E U : EdgeSet k) (j : ℕ) : ℝ :=
  outsidePairs j + (2:ℕ)*(#(support U):ℝ)*j + #(insidePairs E U)

/-- Exact terminal recurrence with 2j independent outside vertices of residual degree one.
U consists of the target edges still missing on the prescribed side. -/
def tailProb (E U : EdgeSet k) (j : ℕ) : ℝ :=
  if _h : U.Nonempty then
    ((if _ : j = 0 then 0 else outsidePairs j * tailProb E U (j-1)) +
      ∑ p ∈ U.attach, tailProb E (U.erase p.1) j) / pairCount E U j
  else 1
termination_by #U + j
decreasing_by
  · omega
  · rw [card_erase_of_mem p.2]
    have := card_pos.mpr _h
    omega

def layer (d e : ℕ) := (2*e+d-1)/d

def rising (D j r : ℕ) : ℝ := ∏ i ∈ range r, ((2:ℕ)*(j:ℝ)+D+i+1)

def scaled (E : EdgeSet k) (j : ℕ) := rising 0 j k * tailProb E E j

def charge (d : ℕ) (E U : EdgeSet k) (j : ℕ) :=
  rising k j (layer d #U) * tailProb E U j

def factor (d k J e : ℕ) : ℝ :=
  if layer d e = layer d (e-1) then 1/((2:ℕ)*(J:ℝ)+1)
  else ((2:ℕ)*(J:ℝ)+(2:ℕ)+k+layer d e)/((2:ℕ)*(J:ℝ)+1)

/-- An upper bound on the accumulated weighted contribution from a state. -/
def allowance (d J : ℕ) (E U : EdgeSet k) (j : ℕ) : ℝ :=
  if _h : U.Nonempty then
    charge d E U j / j + factor d k J #U *
      ∑ p ∈ U.attach, allowance d J E (U.erase p.1) j
  else charge d E U j / j
termination_by #U
decreasing_by
  rw [card_erase_of_mem p.2]
  have := card_pos.mpr _h
  omega

def tailError (d J : ℕ) (E : EdgeSet k) (j : ℕ) : ℝ :=
  (∑ p ∈ E, allowance d J E (E.erase p) j)/(2:ℕ)

end LateClique
-- END TERMINAL DEFINITIONS
