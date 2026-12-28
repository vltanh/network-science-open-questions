module

public import FiniteSpectrum.Green

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

variable {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ}

lemma Stationary.iter (hp : Stationary P μ) (g : X → ℝ) (d : ℕ) :
    avg μ (P^[d] g) = avg μ g := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', hp.inv, ih]

lemma equilibrium (hp : Stationary P μ) {d : ℕ} (hf : forgets P d)
    (g : X → ℝ) (x : X) : P^[d] g x = avg μ g := by
  calc
    _ = (∑ y, μ y) * P^[d] g x := by rw [hp.norm, one_mul]
    _ = avg μ (P^[d] g) := by
      rw [sum_mul]
      exact sum_congr rfl (fun y _ => by rw [hf g x y])
    _ = _ := hp.iter g d

/-- Sum the cut functional until the chain forgets its start. `lem:time` -/
theorem finiteTime {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ}
    {d : ℕ} {r : ℝ} (hp : Stationary P μ) (hf : forgets P d)
    (hs : ∀ g, Binary g → ∀ t < d, ∀ x y, (P^[t] g) x - (P^[t] g) y ≤ r^t)
    (g : X → ℝ) (hg : Binary g) :
    spread μ g ≤ duration d r * energy P μ g g := by
  have e : (∑ t ∈ range d, energy P μ g (P^[t] g)) = spread μ g := by
    unfold energy spread
    rw [sum_comm]
    simp only [← mul_sum, ← Function.iterate_succ_apply' P]
    have h (x : X) : (∑ t ∈ range d, (P^[t] g x - P^[t+1] g x)) = g x - avg μ g := by
      rw [sum_range_sub' (fun t => P^[t] g x), equilibrium hp hf, Function.iterate_zero_apply]
    have b (x : X) : g x * (g x - avg μ g) = g x * (1 - avg μ g) := by
      rcases hg x with hx|hx <;> simp [hx]
    simp only [h,b,← mul_assoc,← sum_mul]
    rfl
  rw [← e, duration, sum_mul]
  exact sum_le_sum fun t ht => spanBound hp hg (hs g hg t (mem_range.mp ht))

end FiniteSpectrum
