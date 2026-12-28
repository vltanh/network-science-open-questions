module

public import ExcessClock.Mixture

@[expose] public section
open Finset Filter Function Real Topology
open scoped Classical
noncomputable section

namespace ExcessClock


lemma gamma_shift {x : ℝ} (hx : 0 < x) : Gamma (x+2) = (x+1)*x*Gamma x := by
  rw [show x+2 = x+1+1 by ring, Gamma_add_one (s := x+1) (by positivity),
    Gamma_add_one hx.ne', mul_assoc]

/-- Recurrence of the critical mean at consecutive excesses. See `lem:step`. -/
theorem meanStep (r : ℕ) (hr : 0 < r) :
    u (r+1) = u r * (r-1/3 : ℝ) * (r+1/6 : ℝ) / ((r-1/2 : ℝ) * r) := by
  have h : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have ha : 0 < (2*r - 2/3 : ℝ) := by linarith
  have hb : 0 < (2*r-1 : ℝ) := by linarith
  have hc : 0 < (r-1/2 : ℝ) := by linarith
  have hd := Real.Gamma_pos_of_pos hb
  have he : 0 < (2*r-1 : ℝ)+1 := by linarith
  have hf : 0 < (r : ℝ) := by linarith
  unfold u
  push_cast
  rw [show 2*((r : ℝ)+1)-2/3 = 2*r-2/3 + 2 by ring,
      show 2*((r : ℝ)+1)-1 = 2*r-1 + 2 by ring, gamma_shift ha, gamma_shift hb]
  field_simp
  ring

lemma atom_step (j : ℕ) :
    atom (j+1) = atom j * (j+1 : ℝ) * (j+2 : ℝ) /
      ((j+13/6 : ℝ)*(j+17/6 : ℝ)) := by
  rw [atom_formula, atom_formula, ratios.2.2 j]
  push_cast
  field_simp
  ring

/-- The weighted critical mean is a single hypergeometric term. See `lem:term`. -/
theorem term (j : ℕ) : atom j * u (j+2) / 2 = (5 * u 2 / 154) * coeff j := by
  induction j with
  | zero =>
    rw [atom_formula, coeff, ratios.2.1]
    push_cast
    ring
  | succ j ih =>
    rw [meanStep (j+2) (by omega),
        atom_step, coeff]
    push_cast
    rw [show ∀ a b x y : ℝ, a * (b * x * y / ((j+3/2 : ℝ)*(j+17/6 : ℝ))) =
          (a*b) * x * y / ((j+3/2 : ℝ)*(j+17/6 : ℝ)) by intros; ring, ← ih]
    rw [show (j : ℝ)+2 - 1/2 = j+3/2 by ring]
    field_simp
    ring

end ExcessClock
