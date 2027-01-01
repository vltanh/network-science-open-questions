module

public import Pendant.OctopusSwap

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant.Octopus

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Mixed energy, with the ordered pairs (i,j) and (k,l). -/
def cross (r : ℕ) (f : Finset V → ℝ) (i j k l : V) :=
  bracket r (diff i j f) (diff k l f)

def Separate (i j k l : V) :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

/-- Contribution from disjoint transpositions. -/
def pairing (r : ℕ) (f : Finset V → ℝ) (i j k l : V) :=
  if Separate i j k l then cross r f i j k l else 0

lemma pairing_sq (r : ℕ) (f : Finset V → ℝ) {i j k l : V} (hs : Separate i j k l) :
    (∑ A ∈ layer V r, diff i j (diff k l f) A ^ 2) = 4 * pairing r f i j k l := by
  rw [pairing, ite_eq_left hs, cross]
  simp only [sq]
  change bracket r (diff i j (diff k l f)) (diff i j (diff k l f)) = _
  obtain ⟨_, hik, hil, hjk, hjl, _⟩ := hs
  rw [diff_sq, diff_comm hik hil hjk hjl, diff_sq, ← diff_adjoint, bracket_symm]
  ring

lemma pairing_nonneg (r : ℕ) (f : Finset V → ℝ) (i j k l : V) :
    0 ≤ pairing r f i j k l := by
  by_cases h : Separate i j k l
  · have hn := (pairing_sq r f h).symm
    have hp : 0 ≤ 4 * pairing r f i j k l :=
      hn.trans_ge (sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hp]
  rw [pairing, ite_eq_right h]

private lemma sq_sum_four {u a b c d : ℝ} (h : u + u = a + b + c + d) :
    u ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have he : (u+u)^2 = (a+b+c+d)^2 := congrArg (fun t : ℝ => t^2) h
  linarith only [he, sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

private lemma pairing_le_aux (r : ℕ) (f : Finset V → ℝ) {i j k l x : V}
    (hs : Separate i j k l) (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) :
    pairing r f i j k l ≤ pairing r f x j k l + pairing r f i x k l +
      pairing r f i j x l + pairing r f i j k x := by
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := hs
  have h₀ : Separate i j k l := ⟨hij, hik, hil, hjk, hjl, hkl⟩
  have h₁ : Separate x j k l := ⟨hj.symm, hk.symm, hl.symm, hjk, hjl, hkl⟩
  have h₂ : Separate i x k l := ⟨hi, hik, hil, hk.symm, hl.symm, hkl⟩
  have h₃ : Separate i j x l := ⟨hij, hi, hil, hj, hjl, hl.symm⟩
  have h₄ : Separate i j k x := ⟨hij, hik, hi, hjk, hj, hk⟩
  have h : (∑ A ∈ layer V r, diff i j (diff k l f) A ^ 2) ≤
      ∑ A ∈ layer V r,
        (diff x j (diff k l f) (flipSites i x A) ^ 2 +
          diff i x (diff k l f) (flipSites x j A) ^ 2 +
          diff i j (diff x l f) (flipSites k x A) ^ 2 +
          diff i j (diff k x f) (flipSites x l A) ^ 2) := by
    apply sum_le_sum
    intro A _
    apply sq_sum_four
    have hleft := diff_triangle hi hj hij (diff k l f) A
    have hright := diff_triangle hk hl hkl (diff i j f) A
    rw [← diff_comm hik hil hjk hjl, ← diff_comm hi hil hj hjl, ← diff_comm hik hi hjk hj]
      at hright
    exact (congrArg₂ (· + ·) hleft hright).trans (add_assoc _ _ _).symm
  simp only [sum_add_distrib] at h
  rw [sum_flip r i x (fun A => diff x j (diff k l f) A ^ 2),
    sum_flip r x j (fun A => diff i x (diff k l f) A ^ 2),
    sum_flip r k x (fun A => diff i j (diff x l f) A ^ 2),
    sum_flip r x l (fun A => diff i j (diff k x f) A ^ 2),
    pairing_sq r f h₀, pairing_sq r f h₁, pairing_sq r f h₂,
    pairing_sq r f h₃, pairing_sq r f h₄] at h
  linarith only [h]

/-- Replace a single site by x and sum over all positions. -/
lemma pairing_le (r : ℕ) (f : Finset V → ℝ) (i j k l x : V) :
    pairing r f i j k l ≤ pairing r f x j k l + pairing r f i x k l +
      pairing r f i j x l + pairing r f i j k x := by
  by_cases hs : Separate i j k l
  · by_cases hi : i = x
    · subst x; simp [pairing, Separate]
    by_cases hj : j = x
    · subst x; simp [pairing, Separate]
    by_cases hk : k = x
    · subst x; simp [pairing, Separate]
    by_cases hl : l = x
    · subst x; simp [pairing, Separate]
    exact pairing_le_aux r f hs hi hj hk hl
  have hz : pairing r f i j k l = 0 := ite_eq_right hs
  rw [hz]
  exact add_nonneg (add_nonneg (add_nonneg (pairing_nonneg _ _ _ _ _ _)
    (pairing_nonneg _ _ _ _ _ _)) (pairing_nonneg _ _ _ _ _ _)) (pairing_nonneg _ _ _ _ _ _)

end Pendant.Octopus
