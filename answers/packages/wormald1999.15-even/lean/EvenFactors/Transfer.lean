module

public import EvenFactors.Constants

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EvenFactors

variable {V : Type}

open Filter

private theorem normalize (p s : ℕ → ℝ) (a : ℝ)
    (hs : Tendsto s atTop (nhds a)) (ha : 0 < a) :
    Tendsto (fun n => p n / s n) atTop (nhds 0) ↔ Tendsto p atTop (nhds 0) := by
  constructor
  · intro h
    have h' := h.mul hs
    rw [zero_mul] at h'
    apply h'.congr'
    filter_upwards [hs.eventually_ne ha.ne'] with n hn
    exact div_mul_cancel₀ (p n) hn
  · intro h
    have h' := h.div hs ha.ne'
    rw [zero_div] at h'
    exact h'

/-- Transfer mutual contiguity through conditioning and projection. See `thm:projection`. -/
theorem projection {Ω Γ : ℕ → Type} (P Q : ∀ n, Set (Ω n) → ℝ)
    (S : ∀ n, Set (Ω n)) (f : ∀ n, Ω n → Γ n) (a b : ℝ)
    (hp : Filter.Tendsto (fun n => P n (S n)) Filter.atTop (nhds a))
    (hq : Filter.Tendsto (fun n => Q n (S n)) Filter.atTop (nhds b))
    (ha : 0 < a) (hb : 0 < b) (h : contiguous P Q) :
    contiguous (restricted P S f) (restricted Q S f) := by
  intro A
  let E (n : ℕ) := S n ∩ f n ⁻¹' A n
  exact (normalize (fun n => P n (E n)) _ a hp ha).trans
    ((h E).trans (normalize (fun n => Q n (E n)) _ b hq hb).symm)

end EvenFactors
