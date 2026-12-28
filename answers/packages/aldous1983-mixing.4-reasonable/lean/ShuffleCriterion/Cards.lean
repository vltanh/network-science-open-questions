module

public import ShuffleCriterion.Defs

@[expose] public section
open Finset
open scoped Classical Fin.CommRing
noncomputable section

namespace ShuffleCriterion

open Equiv Equiv.Perm

variable {n D : ℕ} {A : Set (Deck n)}

private lemma from_list (w : List (Deck n)) (h : ∀ a ∈ w, a ∈ A ∨ a⁻¹ ∈ A) :
    ∃ z : ℤ, Word A w.prod z w.length := by
  induction w with
  | nil => exact ⟨0, Word.empty⟩
  | cons a w ih =>
    obtain ⟨z, hz⟩ := ih (fun x hx => h x (by simp [hx]))
    rcases h a (by simp) with ha | ha
    · refine ⟨1 + z, ?_⟩
      simpa [Nat.add_comm] using (Word.letter a ha).mul hz
    · refine ⟨-1 + z, ?_⟩
      simpa [Nat.add_comm] using (Word.letter _ ha).inv.mul hz

private lemma represent (h : Diameter A D) (g : Deck n) :
    ∃ z : ℤ, ∃ k ≤ D, Word A g z k := by
  obtain ⟨w, hw, hk, rfl⟩ := h g
  obtain ⟨z, he⟩ := from_list w hw
  exact ⟨z, _, hk, he⟩

private lemma pair (h : Diameter A D) (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ k ≤ 4 * D, Word A (swap a b * swap c d) 0 k := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_swap hcd hab)
  obtain ⟨z, k, hk, hx⟩ := represent h g
  obtain ⟨w, m, hm, hy⟩ := represent h (swap c d)
  have he := ((hx.mul hy).mul hx.inv).mul hy.inv
  rw [hg, swap_inv, show z + w + -z + -w = 0 by omega] at he
  exact ⟨_, by omega, he⟩

private lemma moved (g : Deck n) (hg : g ≠ 1) : ∃ x, g x ≠ x := by
  by_contra! h
  exact hg (Equiv.Perm.ext h)

private lemma even_word (h : Diameter A D) (g : Deck n) (hg : sign g = 1) :
    ∃ k ≤ 4 * g.support.card * D, Word A g 0 k := by
  by_cases hi : g = 1
  · subst g
    exact ⟨0, Nat.zero_le _, Word.empty⟩
  obtain ⟨x, hx⟩ := moved g hi
  let u : Deck n := swap x (g x) * g
  have hu : sign u = -1 := by simp [u, sign_swap hx.symm, hg]
  have hu' : u ≠ 1 := by intro hu'; rw [hu', sign_one] at hu; contradiction
  obtain ⟨y, hy⟩ := moved u hu'
  let v : Deck n := swap y (u y) * u
  have hv : sign v = 1 := by unfold v; rw [sign_mul, sign_swap hy.symm, hu]; simp
  have hcard : v.support.card < g.support.card :=
    (card_support_swap_mul hy).trans (card_support_swap_mul hx)
  obtain ⟨m, hm, hm'⟩ := even_word h v hv
  obtain ⟨k, hk, hk'⟩ := pair h _ _ _ _ hx.symm hy.symm
  have hl : 4 * D + 4 * v.support.card * D ≤ 4 * g.support.card * D := by
    have hs := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 hcard)
    simpa only [Nat.mul_succ, Nat.add_mul, add_comm] using hs
  refine ⟨k + m, (Nat.add_le_add hk hm).trans hl, ?_⟩
  have hr := hk'.mul hm'
  rw [mul_assoc, show swap y (u y) * v = u from swap_mul_self_mul _ _ _,
      show swap x (g x) * u = g from swap_mul_self_mul _ _ _] at hr
  exact hr
termination_by g.support.card

private lemma support_bound (g : Deck n) : g.support.card ≤ n := by
  simpa using g.support.card_le_univ

/-- Ordinary diameter and both parities suffice on a deck. See `thm:cards`. -/
theorem cards (n : ℕ) (P : Law (Deck n)) (η : ℝ) (D : ℕ)
    (ha : ∀ A : Set (Deck n), Large P η A → Diameter A D ∧ Both A) :
    Robust P η (4 * n * D + 2) := by
  intro A hA g
  obtain ⟨hd, x, hx, y, hy, he⟩ := ha A hA
  have hg (u : Deck n) (hu : sign u = 1) :
      ∃ k ≤ 4 * n * D, Word A u 0 k := by
    obtain ⟨k, hk, hw⟩ := even_word hd u hu
    exact ⟨k, hk.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (support_bound u))), hw⟩
  rcases Int.units_eq_one_or (sign g) with hg' | hg'
  · obtain ⟨k, hk, hw⟩ := hg g hg'
    exact ⟨k, by omega, hw⟩
  · obtain ⟨k, hk, hw⟩ := hg (g * (x * y⁻¹)⁻¹) (by rw [sign_mul, sign_inv, hg', he]; simp)
    have he' := hw.mul ((Word.letter x hx).mul (Word.letter y hy).inv)
    rw [mul_assoc, inv_mul_cancel, mul_one] at he'
    exact ⟨k + 2, by omega, by simpa using he'⟩

private lemma spread_swap (ha : Spread A D) (i j : Fin n) (hij : i ≠ j) :
    ∃ m ≤ 2 * D + 2, Word A (swap i j) 0 m := by
  obtain ⟨x, hx, y, hy, a, b, _, hab, hp⟩ := ha
  obtain ⟨g, z, k, hk, hw, hi, hj⟩ := hp i j hij
  have hr := (hw.mul ((Word.letter x hx).mul (Word.letter y hy).inv)).mul hw.inv
  rw [hab, mul_swap_eq_swap_mul, mul_inv_cancel_right, hi, hj,
    show z + (1 + -1) + -z = 0 by omega] at hr
  exact ⟨_, by omega, hr⟩

private lemma spread_word (ha : Spread A D) (g : Deck n) :
    ∃ k ≤ (2 * D + 2) * g.support.card, Word A g 0 k := by
  by_cases hi : g = 1
  · subst g
    exact ⟨0, Nat.zero_le _, Word.empty⟩
  obtain ⟨x, hx⟩ := moved g hi
  let u : Deck n := swap x (g x) * g
  have hcard : u.support.card < g.support.card := card_support_swap_mul hx
  obtain ⟨k, hk, hw⟩ := spread_word ha u
  obtain ⟨m, hm, hm'⟩ := spread_swap ha _ _ hx.symm
  have he := hm'.mul hw
  rw [show swap x (g x) * u = g from swap_mul_self_mul _ _ _] at he
  refine ⟨m + k, (Nat.add_le_add hm hk).trans ?_, he⟩
  simpa only [Nat.mul_succ, add_comm] using Nat.mul_le_mul_left (2 * D + 2) hcard
termination_by g.support.card

/-- A movable swap gives a criterion in terms of ordered pairs of positions. See `thm:swap`. -/
theorem localSwap (n : ℕ) (P : Law (Deck n)) (η : ℝ) (D : ℕ)
    (ha : ∀ A : Set (Deck n), Large P η A → Spread A D) :
    Robust P η ((2 * D + 2) * n) := by
  intro A hA g
  obtain ⟨k, hk, hw⟩ := spread_word (ha A hA) g
  exact ⟨k, hk.trans (Nat.mul_le_mul_left _ (support_bound g)), hw⟩

end ShuffleCriterion
