module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace IsomerDelay

variable {G X H D : Type*} [Group G] [MulAction G X] [MulAction G H] [MulAction G D]

/-- The first coordinate describes a lower graph and the second a signed edit.
The action moves all labels. The lower table and a stabilizer orbit give the
two normalizing maps. -/
structure Atlas (G X H D : Type*) [Group G]
    [MulAction G X] [MulAction G H] [MulAction G D] where
  lift : H → D → X
  allowed : H → D → Prop
  equiv : ∀ (g : G) h d, lift (g • h) (g • d) = g • lift h d
  stable : ∀ (g : G) h d, allowed h d → allowed (g • h) (g • d)
  base : H → G
  same : ∀ (g : G) h, base (g • h) • (g • h) = base h • h
  mark : H → D → G
  fixes : ∀ h d, mark h d • h = h
  least : ∀ (g : G) h d, g • h = h → mark h (g • d) • (g • d) = mark h d • d

namespace Atlas

variable (A : Atlas G X H D)

def transport (h : H) (d : D) : G :=
  A.mark (A.base h • h) (A.base h • d) * A.base h

def key (h : H) (d : D) : H × D :=
  (A.transport h d • h, A.transport h d • d)

def keys (x : X) : Set (H × D) :=
  {p | ∃ h d, A.allowed h d ∧ A.lift h d = x ∧ A.key h d = p}

def aligned (h : H) (d : D) (h' : H) (d' : D) : G :=
  (A.transport h' d')⁻¹ * A.transport h d

end Atlas

end IsomerDelay
