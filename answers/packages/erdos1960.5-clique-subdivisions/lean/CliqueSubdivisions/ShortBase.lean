module

public import CliqueSubdivisions.ShortLinkBase
public import CliqueSubdivisions.ArmsSuppress

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short

variable {I V α : Type} {f : I → V} {root : α → I} {P : I → I}
  {L : V → Option α} {a : α} {d : ℕ} {i : I}

/-- A slot reachable by an arm along at most d matching edges. -/
inductive Trace (f : I → V) (root : α → I) (P : I → I) (L : V → Option α)
    (a : α) : ℕ → I → Prop
  | start : Trace f root P L a 0 (root a)
  | wait {d : ℕ} {i : I} (h : Trace f root P L a d i) : Trace f root P L a (d+1) i
  | next {d : ℕ} {i j : I} (pre : Trace f root P L a d i)
      (he : L (f (P i)) = some a) (hj : f j = f (P i)) : Trace f root P L a (d+1) j

lemma Trace.mono {t : ℕ} (h : Trace f root P L a d i) (hd : d ≤ t) :
    Trace f root P L a t i := by
  induction hd with
  | refl => exact h
  | step _ ih => exact .wait ih

lemma Trace.extend {L' : V → Option α}
    (h : Trace f root P L a d i) (he : ∀ v b, L v = some b → L' v = some b) :
    Trace f root P L' a d i := by
  induction h with
  | start => exact .start
  | wait _ ih => exact .wait ih
  | next _ hv hj ih => exact .next ih (he _ _ hv) hj

variable [DecidableEq I] [DecidableEq V] [Fintype I]

def clean (f : I → V) (U : Finset I) :=
  U.filter fun i => (Arms.fibre f (f i)).card = 2

def big (f : I → V) (U : Finset I) := U \ clean f U

/-- Disjoint labelled arms and short links across untouched degree-two vertices. -/
def Connected (T J : ℕ) (f : I → V) (root : α → I) (P : I → I) : Prop :=
  ∃ (U : Finset I) (L : V → Option α), (∀ i ∈ U, Arms.fibre f (f i) ⊆ U) ∧
    (∀ i ∈ U, L (f i) = none) ∧ (∀ i ∈ U, ∀ a, f i ≠ f (root a)) ∧
    (∀ a, L (f (root a)) = none) ∧ ∀ a b, a ≠ b →
      ∃ i j, i ∉ U ∧ j ∉ U ∧ Trace f root P L a T i ∧ Trace f root P L b T j ∧
        Link P (Arms.through f) (clean f U) i j (J+1)

end Short
end CliqueSubdivisions
