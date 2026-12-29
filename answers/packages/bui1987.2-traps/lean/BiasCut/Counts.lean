module

public import BiasCut.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BiasCut



/-- A positive sum of extremal regular gains forces adjacency. See `lem:parity`. -/
theorem parity (d i j e : ℤ) (he : e ≤ 1)
    (hp : score (2*i-d) (2*j-d) e ≤ 0) :
    (2*i-d)+(2*j-d) ≤ 0 ∨ ((2*i-d)+(2*j-d) = 2 ∧ e = 1) := by
  unfold score at hp
  omega

/-- An extremal cost improvement preserves a fixed secondary minimizer. See `lem:preserve`. -/
theorem preserve {I : Type} (c c' : I → ℤ) (p : I → ℕ) (i : I) (a : ℤ)
    (h : lexBest c p i) (hi : c' i = c i - a) (hs : ∀ j, c j - a ≤ c' j) :
    lexBest c' p i := by
  intro j
  rcases h j with hlt | ⟨heq, hp⟩
  · left
    linarith [hs j]
  · rcases (hs j).eq_or_lt with eq | lt
    · exact Or.inr ⟨by omega, hp⟩
    · exact Or.inl (by omega)

/-- Lowering all maximizers supplies compatibility. See `lem:drop`. -/
theorem lowerMax {I : Type} (f g : I → ℤ) (u v : ℤ) (hs : u+v = 2)
    (h : ∀ i, f i = u ∨ f i ≤ u-2) (hn : ∀ i, g i ≤ f i)
    (hd : ∀ i, f i = u → g i ≤ u-2) : ∀ i, g i + v ≤ 0 := by
  intro i
  specialize hn i
  rcases h i with eq | le
  · specialize hd i eq
    omega
  · omega

/-- Compatible side bounds preclude every improving swap. See `lem:combine`. -/
theorem combine (u v x y e : ℤ) (hm : u+v ≤ 0)
    (hx : x ≤ u) (hy : y ≤ v) (he : 0 ≤ e) : score x y e ≤ 0 := by
  unfold score
  omega

/-- A two-edge switching can improve any cut by at most two. See `lem:change`. -/
theorem repack (a b c d : Bool) :
    ((if a != c then (1:ℤ) else 0) + (if b != d then 1 else 0)) ≥
    (if a != b then 1 else 0) + (if c != d then 1 else 0) - 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- A sparse marked set has average gain strictly above three. See `lem:sparse`. -/
theorem sparseMargin (d u e t : ℤ) (hu : 0 < u) (hd : 32 ≤ d)
    (he : 16*e ≤ d*u) (ht : 4*t ≤ d*u) :
    3*u < d*u-4*e-2*t := by
  nlinarith

/-- Each endpoint of a best pair is within two of its individual maximum. See `lem:choice`. -/
theorem bestPair (a b x y e f : ℤ) (he : e ≤ 1)
    (hf : 0 ≤ f) (hx : x ≤ a) (hy : y ≤ b)
    (hm : score a b e ≤ score x y f) :
    a-2 ≤ x ∧ b-2 ≤ y := by
  unfold score at *
  omega

/-- The mean cut decomposes into a balanced value and quadratic deficits. See `lem:barrier`. -/
theorem barrier (x y n d : ℝ) (hn : 0 < n) :
    d*(x*(1-x/n) + y*(1-y/n)) =
    d*n/2 - d*(n-x-y)^2/(2*n) - d*(x-y)^2/(2*n) := by
  field_simp
  ring

end BiasCut
