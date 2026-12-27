module

public import BalancedBlocks.WheelSpace

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

namespace Wheel

variable (σ : Equiv.Perm C) (Z : Submodule ℝ ((Bool × C) → ℝ))
variable (pattern : ∀ z, z ∈ Z ↔ ∀ i, z (true, i) = z (false, i) - z (false, σ i))

private theorem seed_sum (i : C) (f : Bool × C → ℝ) :
    ∑ j, f j * seed σ i j = f (true, i) - f (true, σ.symm i) + f (false, i) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [seed, ← σ.eq_symm_apply, mul_sub, mul_ite, sum_sub_distrib]

include pattern

variable {w : Bool × C → ℝ} {R : Bool × C → Bool × C → ℝ}

private theorem neighbors (resp : Response Z w R) (diag : ∀ i, R i i = 1) (i : C) :
    R (false, i) (false, σ i) = 1 / 2 := by
  have row (j : Bool × C) := (pattern _).mp (resp j).1 i
  have h := row (true, i)
  rw [diag, resp.symm (true, i), resp.symm (true, i), row, row, diag, diag,
    resp.symm (false, σ i)] at h
  linarith

theorem irrational (next : ∀ i, σ i ≠ i) (second : ∀ i, σ (σ i) ≠ i)
    (third : ∀ i, σ (σ (σ i)) ≠ i) (orbit : ∀ i j : C, ∃ k : ℕ, (⇑σ)^[k] i = j)
    (hw : Shape Z w) (b : C) (α : ℚ) (ratio : (α : ℝ) = w (false, b) / w (true, b)) :
    False := by
  have uniform := rotate σ Z pattern w hw next second orbit
  obtain ⟨pos, R, resp, diag⟩ := hw
  let r (i : C) := R (false, b) (false, i)
  have pos' : 0 < (α : ℝ) := by rw [ratio]; exact div_pos (pos _) (pos _)
  have half := neighbors σ Z pattern resp diag
  have other : r (σ.symm b) = 1 / 2 := by
    have h := half (σ.symm b)
    rw [σ.apply_symm_apply, resp.symm] at h
    exact h
  apply no_rational_ratio σ b r α pos' orbit next second third (diag _) (half b) other
  intro i hi
  have eval := (resp (false, b)).2 _ (seed_mem σ Z pattern i)
  rw [seed_sum] at eval
  have row := (pattern _).mp (resp (false, b)).1
  rw [row i, row (σ.symm i), σ.apply_symm_apply,
    uniform true i b, uniform true (σ.symm i) b, uniform false i b] at eval
  have zero : seed σ i (false, b) = 0 := by simp [seed, hi.symm]
  rw [zero] at eval
  rw [ratio, div_mul_eq_mul_div, div_eq_iff (pos _).ne']
  unfold r
  linarith

end Wheel

omit [Fintype C] in
private theorem rational_mass (a : E → C) (i j : C) :
    ∃ q : ℚ, (q : ℝ) = mass a i / mass a j := by
  refine ⟨(↑(#(univ.filter fun e => a e = i)) : ℚ) / ↑(#(univ.filter fun e => a e = j)), ?_⟩
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rfl

/-- No balanced drawing realizes a wheel with at least four rim vertices. See `thm:wheel`. -/
theorem wheel_obstruction (G : Net V E) [Nonempty V] [Nonempty E] (h : G.Connected)
    (σ : Equiv.Perm C) (orbit : ∀ i j : C, ∃ k : ℕ, (⇑σ)^[k] i = j)
    (next : ∀ i, σ i ≠ i) (second : ∀ i, σ (σ i) ≠ i)
    (third : ∀ i, σ (σ (σ i)) ≠ i) (Z : Submodule ℝ ((Bool × C) → ℝ))
    (pattern : ∀ z, z ∈ Z ↔ ∀ i, z (true, i) = z (false, i) - z (false, σ i))
    (a : E → Bool × C) (s : E → ℝ) (D : Drawing G Z a s) : ¬ G.Balanced := by
  intro bal
  have T := Wheel.template σ Z pattern next second
  obtain ⟨t, pos, shape⟩ := D.extract_shape h T bal
  let b := (a (Classical.arbitrary E)).2
  obtain ⟨q, eq⟩ := rational_mass a (false, b) (true, b)
  refine Wheel.irrational σ Z pattern next second third orbit shape b q ?_
  rw [eq]
  exact (mul_div_mul_left (mass a (false, b)) (mass a (true, b)) pos.ne').symm

end BalancedBlocks
