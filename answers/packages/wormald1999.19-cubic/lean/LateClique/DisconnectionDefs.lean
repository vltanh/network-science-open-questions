module

public import LateClique.SmallDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN DISCONNECTION DEFINITIONS
namespace LateClique

def onePiece {V : Type} [Fintype V] (G : Graph V) (U : Finset V) : Prop :=
  U.Nonempty ∧ ∀ S : Finset V, S.Nonempty → S ⊂ U →
    ∃ x ∈ S, ∃ y ∈ U, y ∉ S ∧ G x y

def leadingShape {V : Type} [Fintype V] (d k : ℕ) (G : Graph V) : Prop :=
  disconnected G ∧ ∃ S : Finset V, #S = k ∧ smallFinish d S G ∧ onePiece G Sᶜ

def raw (n d : ℕ) : ℝ := process (V := Fin n) d disconnected

def rareRegularShape (n d : ℕ) : ℝ :=
  process (V := Fin n) d (fun G => regular d G ∧ leadingShape d (d+1) G) / joint n d

def minimumSize (n d : ℕ) : ℕ := if Even (d*(n-1)) then 1 else 2

def rareShape (n d : ℕ) : ℝ :=
  process (V := Fin n) d (leadingShape d (minimumSize n d)) / raw n d

def regularConstant (d : ℕ) (L : ℝ) : ℝ :=
  (((2:ℕ)*(d-1).factorial:ℕ):ℝ)^(d+1) * L / (d+1).factorial

def smallConstant (d k : ℕ) : ℝ :=
  ((d-1).factorial:ℝ)^k * (∏ i ∈ range k, ((2*i+1:ℕ):ℝ)) / k.factorial

def emptyCut {V : Type} [Fintype V] (η : ℝ) (G : Graph V) : Prop :=
  ∃ S : Finset V, η * Fintype.card V ≤ #S ∧
    η * Fintype.card V ≤ #Sᶜ ∧ separated G S

end LateClique
-- END DISCONNECTION DEFINITIONS
