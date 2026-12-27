module

public import DimerLimit.Canonical

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {a k : ℕ} {I : Type*} {c : Finset V → I} {B K r μ : ℝ} {j : ℕ}
open Filter Topology

theorem ConstantOn.tilt (f : ConstantOn G c b) (μ : ℝ) :
    ConstantOn G c (DimerLimit.tilt b μ) :=
  fun _ he _ hf eq => congrArg (· + μ) (f _ he _ hf eq)

variable [DecidableEq V] [Fintype I]

theorem pressure_gap (g : Pairs G) (d : Degree G a) (o : OrbitClasses G c)
    (q : Movable G c K) (f : ConstantOn G c b) (h : Box G b B) (pb : 0 ≤ B)
    (t : Saturated G j) (m : (B + limitPrice a k (Fintype.card I)) * K ≤ μ) (α : ℝ) :
    loss G b j μ ≤ loss G b j α + (#G : ℝ) * errorTerm a k (Fintype.card I) := by
  let x := profile (ensemble G) (tilt b μ)
  have r := moved_estimate g d o q h pb (Subset.refl _) (exists_match G)
    (show x = profile (ensemble G) (tilt b μ) from rfl)
    (profile_constant o (f.tilt μ)) (profile_majorized c sized_sub t.1 b)
    (size_eq t.1 b) k α
  have diff : weightSum G x - j ≤ 0 := sub_nonpos.mpr (size_le t _)
  have u := mul_le_mul_of_nonpos_right m diff
  rw [abs_of_nonpos diff] at r
  change log (total (ensemble G) (tilt b μ)) - (j:ℝ)*μ ≤ _
  linarith

theorem endpoint_bound (g : Pairs G) (d : Degree G a) (o : OrbitClasses G c)
    (q : Movable G c K) (f : ConstantOn G c b) (h : Box G b B) (pb : 0 ≤ B)
    (t : Saturated G j) (m : (B + limitPrice a k (Fintype.card I)) * K ≤ μ) :
    0 ≤ loss G b j μ - canonical G b j ∧
      loss G b j μ - canonical G b j ≤ (#G : ℝ) * errorTerm a k (Fintype.card I) := by
  refine ⟨sub_nonneg.mpr (grand_lower t.1 b μ),?_⟩
  have l := ge_of_tendsto' (zero_temperature t b) (b := loss G b j μ -
      (#G : ℝ)*errorTerm a k (Fintype.card I)) (fun α => by
      linarith [pressure_gap g d o q f h pb t m α])
  linarith

/-- Finite saturation estimate. The same constant works at every order
for a given set of labels of edge orbits. Logarithmic edge weights are
bounded in absolute value by B. -/
theorem saturate (I : Type*) [Fintype I] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : Edges V) (c : Finset V → I) (b : Finset V → ℝ)
      (a j k : ℕ) (B μ : ℝ), Pairs G → Degree G a → OrbitClasses G c →
      ConstantOn G c b → Box G b B → 0 ≤ B → Saturated G j →
      (B + limitPrice a k (Fintype.card I)) * K ≤ μ →
      0 ≤ loss G b j μ - canonical G b j ∧
        loss G b j μ - canonical G b j ≤ (#G : ℝ) * errorTerm a k (Fintype.card I) := by
  classical
  obtain ⟨K,p,h⟩ := move_profile I
  refine ⟨K,p,?_⟩
  intro V _ _ G c b a j k B μ g d o f w z t m
  exact endpoint_bound g d o (h V G c g o) f w z t m

end DimerLimit
