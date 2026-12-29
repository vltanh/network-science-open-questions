module

public import LateClique.ComponentDefs
public import LateClique.ExposureDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN CYCLE DEFINITIONS
namespace LastCycles

open LateClique

variable {V : Type} [Fintype V]

/-- A rooted orientation of a simple cycle, permitting chords. -/
def around (l : ℕ) (G : Graph V) (f : Fin l ↪ V) : Prop :=
  ∀ w, G (f w) (f (finRotate l w))

def roots (l : ℕ) (G : Graph V) := univ.filter (around l G)

/-- Each unoriented cycle of length at least three has two orientations per root. -/
def cycles (l : ℕ) (G : Graph V) : ℝ := (#(roots l G):ℝ) / ((2:ℕ)*l:ℕ)

/-- Stop at the first state reaching exposure S, or at the terminal graph. -/
def runTo (d : ℕ) (f : Graph V → ℝ) (S : ℝ) : ℕ → Graph V → ℝ → ℝ
  | 0, G, _ => f G
  | t+1, G, x =>
    if (options d univ G).Nonempty ∧ x < S then
      (∑ p ∈ options d univ G, runTo d f S t (link G p.1 p.2) (x + stepSize d G)) /
        #(options d univ G)
    else f G

def finalMoment (d l r n : ℕ) : ℝ :=
  run d (fun G : Graph (Fin n) => cycles l G ^ r) (d*n/2) emptyGraph

def earlyMoment (d l r n : ℕ) (S : ℝ) : ℝ :=
  runTo d (fun G : Graph (Fin n) => cycles l G ^ r) S (d*n/2) emptyGraph 0

def regularMoment (d l r n : ℕ) : ℝ :=
  run d (fun G : Graph (Fin n) => cycles l G ^ r * indicator (regular d) G)
    (d*n/2) emptyGraph / finish n d

end LastCycles
-- END CYCLE DEFINITIONS
