module

public import PercolationEndpoint.Defs
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open Finset

namespace PercolationEndpoint

lemma phi_iff {u b h : ℝ} (hu : u ≤ 1) :
    b * phi u ≤ h ↔ u * (h+b) ≤ 2*h := by
  rw [phi, ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 2-u)]
  constructor <;> intro H <;> linarith

lemma phi_nonneg {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ phi u :=
  div_nonneg hu.1 (by linarith [hu.2])

lemma phi_pair {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    phi (u+v-u*v) ≤ phi u + phi v := by
  have hx : u+v-u*v ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)]
  have hp : 0 < 1 + phi u * phi v :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (phi_nonneg hu) (phi_nonneg hv))
  have eq : phi (u+v-u*v) * (1 + phi u * phi v) = phi u + phi v := by
    have : 0 < 2-(u+v-u*v) := by linarith
    have : 0 < 2-u := by linarith [hu.2]
    have : 0 < 2-v := by linarith [hv.2]
    unfold phi
    field_simp
    ring
  rw [(eq_div_iff hp.ne').mpr eq]
  exact div_le_self (add_nonneg (phi_nonneg hu) (phi_nonneg hv))
    (le_add_of_nonneg_right (mul_nonneg (phi_nonneg hu) (phi_nonneg hv)))

lemma miss_bounds {I : Type*} (s : Finset I) (u : I → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) : 1 - miss s u ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [miss]
  | @insert i s hi ih =>
    have h0 : 0 ≤ miss s u := by linarith [ih.2]
    have h1 : miss s u ≤ 1 := by linarith [ih.1]
    have hi0 := (hu i).1
    have hi1 := (hu i).2
    rw [show miss (insert i s) u = (1-u i)*miss s u from prod_insert hi]
    constructor <;> nlinarith

lemma phi_union {I : Type*} (s : Finset I) (u : I → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    phi (1 - miss s u) ≤ ∑ i ∈ s, phi (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [miss, phi]
  | @insert i s hi ih =>
    rw [sum_insert hi, show 1 - miss (insert i s) u =
          u i + (1 - miss s u) - u i * (1 - miss s u) by
            rw [show miss (insert i s) u = (1-u i)*miss s u from prod_insert hi]
            ring]
    exact (phi_pair (hu i) (miss_bounds s u hu)).trans (by gcongr)

lemma budget_pos {b p : ℝ} (hb : 0 < b) (hp : p < 1) (k : ℕ) : 0 < budget b p k :=
  mul_pos hb (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sub_nonneg.mpr hp.le) (Nat.cast_nonneg _)))

lemma prob_mul {p w u : ℝ} (hp : p < 1)
    (hw : w ∈ Set.Icc (0 : ℝ) p) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    w*u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hw.1 hu.1, (mul_le_of_le_one_right hw.1 hu.2).trans (hw.2.trans hp.le)⟩

lemma phi_step {b h p w u : ℝ} {k : ℕ} (hb : 0 < b) (hp : p < 1) (hh : b ≤ h)
    (hw : w ∈ Set.Icc (0 : ℝ) p) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hprev : budget b p k * phi u ≤ h) :
    budget b p (k+1) * phi (w*u) ≤ w*h := by
  rw [phi_iff (prob_mul hp hw hu).2]
  have hden : w*h + budget b p (k+1) ≤ h + budget b p k := by
    have hl : b*(1-p) ≤ h*(1-w) :=
      mul_le_mul hh (by linarith [hw.2]) (by linarith) (by linarith)
    unfold budget
    push_cast
    linarith
  calc
    _ ≤ w*u*(h+budget b p k) := mul_le_mul_of_nonneg_left hden (mul_nonneg hw.1 hu.1)
    _ = w*(u*(h+budget b p k)) := mul_assoc _ _ _
    _ ≤ w*(2*h) := mul_le_mul_of_nonneg_left ((phi_iff hu.2).mp hprev) hw.1
    _ = _ := by ring

end PercolationEndpoint
