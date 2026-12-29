module

public import EvenFactors.Tilt

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EvenFactors

variable {V : Type}

/-- Evaluate the central parameters and the parity-corrected Gaussian constant. See `lem:gaussian`. -/
theorem gaussian (d : ℝ) (hd : 3 ≤ d) :
    mean (d-2) 1 = 4/d ∧
    variance (d-2) 1 = 4*(d-2)^2/(d^2*(d-1)) ∧
    variance (d-2) 1 * curvature (d-2) (4/d) = d/(2*(d-1)) ∧
    (1/2 : ℝ) / (1 - d/(2*(d-1))) = (d-1)/(d-2) := by
  have h0 : 0 < d := by linarith
  have h1 : 0 < d-1 := by linarith
  have h2 : 0 < d-2 := by linarith
  have hp : partition (d-2) 1 = d*(d-1)/2 := by unfold partition; ring
  have hm : mean (d-2) 1 = 4/d := by
    rw [mean, hp]
    field_simp
    ring
  have hv : variance (d-2) 1 = 4*(d-2)^2/(d^2*(d-1)) := by
    rw [variance, hm, hp]
    field_simp
    ring
  refine ⟨hm, hv, ?_, ?_⟩
  · rw [hv, curvature, show 2-4/d = 2*(d-2)/d by field_simp; ring,
      show d-2-2+4/d = (d-2)^2/d by field_simp; ring]
    field_simp
    ring
  · rw [show 1-d/(2*(d-1)) = (d-2)/(2*(d-1)) by field_simp; ring]
    field_simp

/-- Compute the densities of contracted units and of the odd ones. See `lem:units`. -/
theorem pathData (d : ℝ) (hd : 3 ≤ d) :
    let a := 2*(d-2)/(d*(d-1))
    let b := 2/(d*(d-1))
    let c := (d-2)*(d-3)/(d*(d-1))
    let H := (d-2)/d
    a+c = H ∧ b/(a+b) = 1/(d-1) ∧ c+a*b/(a+2*b) = H^2 := by
  have h0 : 0 < d := by linarith
  have h1 : 0 < d-1 := by linarith
  dsimp only
  have hsum : 2*(d-2)/(d*(d-1)) + 2/(d*(d-1)) = 2/d := by
    field_simp
    ring
  have hsum' : 2*(d-2)/(d*(d-1)) + 2*(2/(d*(d-1))) = 2/(d-1) := by
    field_simp
    ring
  rw [hsum, hsum']
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Simplify the combined power after the parity contraction. See `lem:power`. -/
theorem parityPower (u v : ℝ) :
    u-1 + 2 * ((u+v)/2-u) = v-1 := by
  ring

/-- Evaluate the trace recurrence for short-cycle colorings. See `lem:trace`. -/
theorem traceRecurrence (d : ℝ) (T : ℕ → ℝ)
    (h0 : T 0 = 2) (h1 : T 1 = d-2)
    (h : ∀ i, T (i+2) = (d-2)*T (i+1) + (d-1)*T i) (j : ℕ) :
    T j = (d-1)^j + (-1)^j := by
  induction j using Nat.twoStepInduction with
  | zero => rw [h0]; norm_num
  | one => rw [h1]; ring
  | more j h0' h1' =>
    rw [h, h1', h0', pow_add (d-1) j 2, pow_add (-1:ℝ) j 2, pow_succ (d-1) j, pow_succ (-1:ℝ) j]
    ring

/-- The overlap and cycle expressions for the limiting log second moment agree. See `lem:moment`. -/
theorem logMoment (U V u v : ℝ) :
    (U+V)/2 + (u^2-1)*U/2 + (v^2-1)*V/2 - 2*(v-1)*V =
      (u^2*U + (v-2)^2*V)/2 := by
  ring

end EvenFactors
