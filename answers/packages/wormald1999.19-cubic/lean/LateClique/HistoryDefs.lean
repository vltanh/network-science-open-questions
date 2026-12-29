module

public import LateClique.StateDefs
public import LateClique.ComponentDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN HISTORY DEFINITIONS
namespace LateClique

open Sum

variable {V : Type} {k m : ℕ}

/-- The accepted edges, as unordered pairs in chronological order. -/
abbrev EdgeHistory (V : Type) := List (Finset V)

/-- Each internal edge carries the number of exterior edges still to come. -/
abbrev Schedule (k : ℕ) := List (ℕ × Finset (Fin k))

/-- Expectation of a test of the final graph and its accepted edge history.
A step after stopping leaves no entry in the history. -/
def history [Fintype V] (d : ℕ) :
    ℕ → Graph V → (Graph V → EdgeHistory V → ℝ) → ℝ
  | 0, G, f => f G []
  | t+1, G, f =>
    if (options d univ G).Nonempty then
      (∑ p ∈ options d univ G, history d t (link G p.1 p.2)
        (fun H w => f H ({p.1, p.2} :: w))) / #(options d univ G)
    else history d t G f

def historyMean [Fintype V] (d : ℕ) (f : Graph V → EdgeHistory V → ℝ) :=
  history d (d * Fintype.card V / 2) emptyGraph f

/-- Split a history along a prescribed cut. Only used on histories with no crossing. -/
def readHistory : EdgeHistory (Fin k ⊕ Fin m) → Schedule k × EdgeHistory (Fin m)
  | [] => ([], [])
  | a :: w =>
    let z := readHistory w
    let b := univ.filter fun v => inr v ∈ a
    if b = ∅ then ((z.2.length, univ.filter fun x => inl x ∈ a) :: z.1, z.2)
    else (z.1, b :: z.2)

/-- Insert the internal edges according to their ranks, preserving ties in list order.
An oversized rank places the edge before the first exterior edge. -/
def insertSchedule : Schedule k → EdgeHistory (Fin m) → EdgeHistory (Fin k ⊕ Fin m)
  | [], w => w.map (fun a => a.image inr)
  | (j,a) :: σ, w =>
    ((w.take (w.length-j)).map fun b => b.image inr) ++
      a.image inl :: insertSchedule σ (w.drop (w.length-j))

def firstRank : Schedule k → ℕ
  | [] => 0
  | (j,_) :: _ => j

/-- Every edge of U occurs once, in nonincreasing rank order, with largest rank at most j. -/
def admissible (U : EdgeSet k) (j : ℕ) : Schedule k → Prop
  | [] => U = ∅
  | (r,a) :: σ => r ≤ j ∧ ∃ p ∈ U, a = {p.1, p.2} ∧ admissible (U.erase p) r σ

/-- The terminal recurrence with a test on the successful schedule. -/
def scheduleMean (E U : EdgeSet k) (j : ℕ) (f : Schedule k → ℝ) : ℝ :=
  if _h : U.Nonempty then
    ((if _ : j = 0 then 0 else outsidePairs j * scheduleMean E U (j-1) f) +
      ∑ p ∈ U.attach, scheduleMean E (U.erase p.1) j
        (fun σ => f ((j,{p.1.1, p.1.2}) :: σ))) / pairCount E U j
  else f []
termination_by #U+j
decreasing_by
  · omega
  · rw [card_erase_of_mem p.2]
    have := card_pos.mpr _h
    omega

def normalizer (E : EdgeSet k) : ℝ := ⨆ j, scaled E j

/-- Probability of a specified schedule under the limiting law. -/
def scheduleProb (E : EdgeSet k) (σ : Schedule k) : ℝ :=
  rising 0 (firstRank σ) k *
    scheduleMean E E (firstRank σ) (fun τ => if τ = σ then 1 else 0) / normalizer E

def markedMean (d : ℕ) (E : EdgeSet k) (g : Schedule k → EdgeHistory (Fin m) → ℝ) : ℝ :=
  historyMean d fun G w =>
    indicator (realizes d E) G * g (readHistory w).1 (readHistory w).2

def independentMean (d : ℕ) (E : EdgeSet k)
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) : ℝ :=
  historyMean d fun _ w => ∑' σ, scheduleProb E σ * g σ w

/-- Label the internal vertices by S and the exterior vertices by its complement. -/
def cliqueLabels (k m : ℕ) (S : Finset (Fin (m+k))) (hs : #S = k) :
    Fin k ⊕ Fin m ≃ Fin (m+k) :=
  let e : Fin k ≃ ↥S := Fintype.equivOfCardEq (by simp [hs])
  let f : Fin m ≃ {v : Fin (m+k) // v ∉ S} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_coe,hs,Fintype.card_fin,
        Nat.add_sub_cancel])
  (e.sumCongr f).trans (Equiv.sumCompl (fun v => v ∈ S))

def uniformSites (k m : ℕ) (f : EdgeHistory (Fin (m+k)) → ℝ)
    (σ : Schedule k) (w : EdgeHistory (Fin m)) : ℝ :=
  (∑ S ∈ (univ : Finset (Fin (m+k))).powersetCard k,
    if h : #S = k then f ((insertSchedule σ w).map fun a => a.image (cliqueLabels k m S h))
    else 0) / (m+k).choose k

def disconnectedHistory (n d : ℕ) (f : EdgeHistory (Fin n) → ℝ) : ℝ :=
  (historyMean d fun G w => indicator (fun H => regular d H ∧ disconnected H) G * f w)
    / joint n d

end LateClique
-- END HISTORY DEFINITIONS
