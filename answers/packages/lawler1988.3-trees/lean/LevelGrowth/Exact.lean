module

public import LevelGrowth.Counts

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace LevelGrowth

variable {α σ : Type}

/-- Realization of integral levels with nonincreasing normalized increments. See `cor:integral`. -/
theorem exactProfile (q : ℕ) (c : ℕ → ℕ) (h₀ : c 0 = 1)
    (hm : ∀ n, q * c n ≤ c (n + 1))
    (hc : ∀ n, c (n + 2) - q * c (n + 1) ≤ q * (c (n + 1) - q * c n)) :
    Realizes q c := by
  let b (n : ℕ) := c (n + 1) - q * c n
  obtain ⟨d, hd, hd₀, hstep⟩ := marker q b hc
  have he : d = c := by
    funext n
    induction n with
    | zero => exact hd₀.trans h₀.symm
    | succ n ih =>
      rw [hstep, ih]
      exact Nat.add_sub_of_le (hm n)
  exact he ▸ hd

/-- One possible marked position gives the factor n plus one. See `cor:linear`. -/
theorem linear (q : ℕ) : Realizes q (fun n => q ^ n * (n + 1)) := by
  let b (n : ℕ) := q ^ (n + 1)
  have hb (n : ℕ) : b (n + 1) ≤ q * b n := by
    dsimp only [b]
    exact (pow_succ' q (n + 1)).le
  obtain ⟨c, hc, hc₀, hstep⟩ := marker q b hb
  have he : c = fun n => q ^ n * (n + 1) := by
    funext n
    induction n with
    | zero => simp [hc₀]
    | succ n ih =>
      rw [hstep, ih]
      dsimp only [b]
      rw [pow_succ' q n]
      ring
  exact he ▸ hc

end LevelGrowth
