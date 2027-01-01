module

public import Pendant.OctopusPair

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant.Octopus

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma cross_left (r : ℕ) (f : Finset V → ℝ) (i k l : V) :
    cross r f i i k l = 0 := by
  simp [cross, bracket, diff, flipSites]

private lemma cross_right (r : ℕ) (f : Finset V → ℝ) (i j k : V) :
    cross r f i j k k = 0 := by
  rw [cross, bracket_symm]
  exact cross_left r f k i j

/-- The contribution assigned to the coincidence of i and k. -/
def share (r : ℕ) (f : Finset V → ℝ) (i j k l : V) :=
  if i = k then moveEnergy r f i j + moveEnergy r f i l - moveEnergy r f j l else 0

private lemma cross_share (r : ℕ) (f : Finset V → ℝ) (i j l : V) :
    2 * cross r f i j i l = share r f i j i l + share r f i j l i +
      (share r f j i i l + share r f j i l i) := by
  by_cases hij : i = j
  · subst j
    simp [cross_left, share, moveEnergy_self]
  by_cases hil : i = l
  · subst l
    simp [cross_right, share, moveEnergy_self, (Ne.symm hij), moveEnergy_symm r f j i]
  by_cases hjl : j = l
  · subst l
    simp [cross, diff_sq, diff_energy, share, moveEnergy_self, hij, (Ne.symm hij),
      moveEnergy_symm r f j i]
    ring
  simp [share, hil, (Ne.symm hij), hjl]
  exact diff_overlap r f (Ne.symm hij) (Ne.symm hil) hjl

/-- The four possible shared endpoints count a repeated edge twice. -/
lemma cross_decomp (r : ℕ) (f : Finset V → ℝ) (i j k l : V) :
    2 * cross r f i j k l = 2 * pairing r f i j k l +
      (share r f i j k l + share r f i j l k +
        (share r f j i k l + share r f j i l k)) := by
  by_cases hik : i = k
  · subst k
    simpa [pairing, Separate] using cross_share r f i j l
  by_cases hil : i = l
  · subst l
    have h : cross r f i j k i = cross r f i j i k := by rw [cross, diff_symm k i, cross]
    rw [h, cross_share]
    simp [pairing, Separate, add_comm]
  by_cases hjk : j = k
  · subst k
    have h : cross r f i j j l = cross r f j i j l := by rw [cross, diff_symm i j, cross]
    rw [h, cross_share]
    simp [pairing, Separate, add_comm]
  by_cases hjl : j = l
  · subst l
    have h : cross r f i j k j = cross r f j i j k := by
      rw [cross, diff_symm i j, diff_symm k j, cross]
    rw [h, cross_share]
    simp [pairing, Separate, add_comm]
  by_cases hij : i = j
  · subst j
    simp [cross_left, pairing, Separate, share, hik, hil]
  by_cases hkl : k = l
  · subst l
    simp [cross_right, pairing, Separate, share, hik, hjk]
  have hs : Separate i j k l := ⟨hij, hik, hil, hjk, hjl, hkl⟩
  simp [pairing, hs, share, hik, hil, hjk, hjl]

end Pendant.Octopus
