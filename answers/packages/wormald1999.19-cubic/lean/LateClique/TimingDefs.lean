module

public import LateClique.HistoryDefs
public import LateClique.SmallDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k : ℕ}

/-- The first internal rank for a specified set of labels. -/
def siteRank (k m : ℕ) (S : Finset (Fin (m+k))) (h : #S = k)
    (w : EdgeHistory (Fin (m+k))) : ℕ :=
  firstRank (readHistory (w.map fun a => a.image (cliqueLabels k m S h).symm)).1

/-- There is a clique component whose first edge has at most j exterior edges after it. -/
def lateClique (d m j : ℕ) (G : Graph (Fin (m+(d+1)))) (w : EdgeHistory (Fin (m+(d+1)))) : Prop :=
  ∃ S, ∃ h : #S = d+1, smallFinish d S G ∧ siteRank (d+1) m S h w ≤ j

/-- Conditional probability of observing such a clique, given disconnection and regularity. -/
def timing (d m j : ℕ) : ℝ :=
  (historyMean d fun G w =>
    indicator (fun H => regular d H ∧ disconnected H) G *
      (if lateClique d m j G w then 1 else 0)) / joint (m+(d+1)) d

def rankCDF (E : EdgeSet k) (j : ℕ) := scaled E j / normalizer E

/-- Length of the shortest suffix containing a whole clique component.
If there is no such component, the length is recorded as zero. -/
def finalSpan (d m : ℕ) (G : Graph (Fin (m+(d+1)))) (w : EdgeHistory (Fin (m+(d+1)))) : ℕ :=
  if h : ∃ j, lateClique d m j G w then (d+1).choose 2 + Nat.find h else 0

/-- Conditional mean of the final segment length, given disconnection and regularity. -/
def spanMean (d m : ℕ) : ℝ :=
  (historyMean d fun G w =>
    indicator (fun H => regular d H ∧ disconnected H) G * finalSpan d m G w) /
      joint (m+(d+1)) d

/-- Conditional probability that a clique exists but the last r edges contain none. -/
def spanTail (d m r : ℕ) : ℝ :=
  (historyMean d fun G w =>
    indicator (fun H => regular d H ∧ disconnected H) G *
      (if r < finalSpan d m G w then 1 else 0)) / joint (m+(d+1)) d

end LateClique
