module

public import Midpoint.Three

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Midpoint

variable {X I : Type}

/-- Inward rounding on the interior and outward rounding on a full interval agree after translation. See `lem:rounding`. -/
theorem rounding (q x : ℕ) (hx : x < q) :
    ((x+1)-(x+1)/2 = 1+digit q x 0) ∧
    ((x+1)+(q-x)/2 = 1+digit q x 1) ∧
    (x-(x+1)/2 = digit q x 0) ∧
    (x+(q-x)/2 = digit q x 1) ∧
    digit q x 0 < q ∧ digit q x 1 < q := by
  simp only [digit,mul_zero,mul_one]
  omega

/-- Binary choices give a single quotient for the iterated state. See `thm:coding`. -/
theorem coding (q x t b : ℕ) (hb : b < 2^t) :
    chain q x t b = (x+q*b)/(2^t) := by
  induction t generalizing b with
  | zero =>
    simp only [pow_zero] at hb
    have : b = 0 := by omega
    simp [chain,this]
  | succ t ih =>
    have hn : 0 < 2^t := Nat.pow_pos (by decide)
    rw [chain,ih _ (Nat.mod_lt _ hn),digit,← Nat.add_mul_div_left _ _ hn,
      Nat.div_div_eq_div_mul,pow_succ]
    have h : x + q*(b % (2^t)) + 2^t*(q*(b/(2^t))) = x + q*b := by
      calc
        _ = x + q*(b % (2^t) + 2^t*(b/(2^t))) := by ring
        _ = x + q*b := by rw [Nat.mod_add_div]
    rw [h]

/-- Each output has a unique preimage for a prescribed parity. See `lem:fibres`. -/
theorem fibres (q j c : ℕ) (hj : j < q) (hc : c < 2) :
    ∃! z : ℕ × ℕ, z.1 < q ∧ z.2 < 2 ∧
      digit q z.1 z.2 = j ∧ (z.1 + q*z.2) % 2 = c := by
  have hq : 0 < q := by omega
  let t := 2*j + c
  refine ⟨(t%q,t/q),?_,?_⟩
  · refine ⟨Nat.mod_lt _ hq,?_,?_,?_⟩
    · dsimp only [t]
      exact (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    · simp only [digit,Nat.mod_add_div,t]
      omega
    · simp only [Nat.mod_add_div,t]
      omega
  · rintro ⟨a,b⟩ ⟨ha,_,h₁,h₂⟩
    simp only [digit] at h₁ h₂ ha
    have he : a + q*b = t := by unfold t; omega
    apply Prod.ext
    · change a = t%q
      rw [← he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    · change b = t/q
      rw [← he,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt ha,zero_add]

end Midpoint
