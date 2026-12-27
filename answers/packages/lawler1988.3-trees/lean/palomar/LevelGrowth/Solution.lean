module

public import LevelGrowth.Main

public section
open Finset
open LevelGrowth Filter Topology
open scoped Classical

namespace LevelGrowthChallenge

variable {α : Type}

theorem subCayley (T : WordTree α) : T.SubCayley := by
  exact LevelGrowth.subCayley T

theorem marker (q : ℕ) (b : ℕ → ℕ) (hb : ∀ n, b (n + 1) ≤ q * b n) :
    ∃ c, Realizes q c ∧ c 0 = 1 ∧ ∀ n, c (n + 1) = q * c n + b n := by
  exact LevelGrowth.marker q b hb

theorem exactProfile (q : ℕ) (c : ℕ → ℕ) (h₀ : c 0 = 1)
    (hm : ∀ n, q * c n ≤ c (n + 1))
    (hc : ∀ n, c (n + 2) - q * c (n + 1) ≤ q * (c (n + 1) - q * c n)) :
    Realizes q c := by
  exact LevelGrowth.exactProfile q c h₀ hm hc

theorem linear (q : ℕ) : Realizes q (fun n => q ^ n * (n + 1)) := by
  exact LevelGrowth.linear q

theorem product (q r : ℕ) (c d : ℕ → ℕ) (hc : Realizes q c) (hd : Realizes r d) :
    Realizes (q * r) (fun n => c n * d n) := by
  exact LevelGrowth.product q r c d hc hd

theorem roundProfile (q : ℕ) (hq : 2 ≤ q) (f : ℕ → ℝ)
    (hm : ∀ n, 0 ≤ delta f n) (hc : ∀ n, delta f (n + 1) ≤ delta f n) :
    ∃ c, Realizes q c ∧ ∀ n, (q : ℝ) ^ n * (1 + f n - f 0) ≤ (c n : ℝ) ∧
      (c n : ℝ) ≤ (q : ℝ) ^ n * (1 + f n - f 0) + ((q : ℝ) ^ n - 1) / (q - 1) := by
  exact LevelGrowth.roundProfile q hq f hm hc

theorem fractional (q : ℕ) (hq : 2 ≤ q) (A β : ℝ) (hA : 0 < A)
    (hβ : 0 < β) (h₁ : β ≤ 1) :
    ∃ c, Realizes q c ∧
      Tendsto (fun n : ℕ => (c n : ℝ) / ((q : ℝ) ^ n * (n : ℝ) ^ β)) atTop (𝓝 A) := by
  exact LevelGrowth.fractional q hq A β hA hβ h₁

theorem growth (q : ℕ) (hq : 2 ≤ q) (A γ : ℝ) (hA : 0 < A) (hγ : 1 < γ) :
    ∃ (α : Type) (_ : Fintype α) (T : WordTree α), T.SubCayley ∧ T.Fertile q ∧
      Tendsto (fun n : ℕ => ((T.level n).card : ℝ) /
        ((q : ℝ) ^ n * (n : ℝ) ^ (γ - 1))) atTop (𝓝 A) := by
  exact LevelGrowth.growth q hq A γ hA hγ

end LevelGrowthChallenge
