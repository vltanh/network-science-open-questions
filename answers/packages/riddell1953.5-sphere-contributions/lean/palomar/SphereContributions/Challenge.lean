module

public import SphereContributions.SeriesDefs
public import SphereContributions.ColourDefs

public section

open SphereContributions

namespace SphereContributionsChallenge

open Finset MeasureTheory Filter Real
open scoped BigOperators Classical Pointwise

section

variable {E : Type} [DecidableEq E]

theorem cuts_exact (A : Finset E) (D : Finset (Finset E)) (m : ℕ) :
    cutCount A D m = (#((A.powersetCard m).filter (hits D)) : ℤ) := by sorry

theorem count_available {n : ℕ} (x : Positions n) (m : ℕ) :
    (cutCount (available x) (cuts n) m : ℝ) =
      ∑ H ∈ stars n m, if x ∈ region H 1 then 1 else 0 := by sorry

end

section

variable {n : ℕ}

theorem stars_eq (hn : 2 ≤ n) (m : ℕ) :
    stars n m = ((bonds n).powersetCard m).filter survives := by sorry

end

section

variable {n : ℕ} {H : Graph n} {r : ℝ} {x : Positions n}

theorem support_cut (hh : hits (cuts n) H) (hr : 0 < r) (hx : x ∈ region H r)
    (i : Vertex n) (c : Fin 3) : |coord x i c| ≤ n*r := by sorry

end

section

variable {n : ℕ} {r : ℝ}

theorem scale_integral (H : Graph n) (hr : 0 < r) :
    volume.real (region H r) = r^(3*n) * integral H := by sorry

end

section

variable {n : ℕ} {H : Graph n} {h : ℝ}

theorem diagram_mesh (hh : hits (cuts n) H) (hp : 0 < h) (hs : 2*h < 1) :
    let C := h^(3*n) * (#((grid n h).filter fun q => point h q ∈ region H 1) : ℝ)
    (1-2*h)^(3*n) * integral H ≤ C ∧ C ≤ (1+2*h)^(3*n) * integral H := by sorry

theorem uniform_mesh (n m : ℕ) (hp : 0 < h) (hs : 2*h < 1) :
    (1-2*h)^(3*n) * contribution n m ≤ meshSum n m h ∧
    meshSum n m h ≤ (1+2*h)^(3*n) * contribution n m := by sorry

end

theorem mesh_error (n m : ℕ) :
    |meshSum n m (spacing n) - contribution n m| ≤
      (1 / ((n : ℝ) + 1)) * contribution n m := by sorry

section

variable {n m : ℕ}

theorem stars_nonempty (hn : 2 ≤ n) (hm : n+1 ≤ m) (hN : m ≤ (n+1).choose 2) :
    (stars n m).Nonempty := by sorry

end

section

variable {n m : ℕ}

theorem contribution_pos (hn : 2 ≤ n) (hm : n+1 ≤ m) (hN : m ≤ (n+1).choose 2) :
    0 < contribution n m := by sorry

theorem relative_limit (m : ℕ → ℕ)
    (hm : ∀ n, 2 ≤ n → n+1 ≤ m n ∧ m n ≤ (n+1).choose 2) :
    Filter.Tendsto (fun n => meshSum n (m n) (spacing n) / contribution n (m n))
      Filter.atTop (nhds 1) := by sorry

end

section

variable {n : ℕ} {a : ℝ}

theorem virial_eq (hn : 2 ≤ n) (m : ℕ) (ha : 0 < a) :
    virial n m a = (-1:ℝ)^(m+1) * (V*a^3)^n * contribution n m := by sorry

theorem virial_limit (m : ℕ → ℕ) (a : ℕ → ℝ)
    (hm : ∀ n, 2 ≤ n → n+1 ≤ m n ∧ m n ≤ (n+1).choose 2)
    (ha : ∀ n, 2 ≤ n → 0 < a n) :
    Filter.Tendsto (fun n => ((-1:ℝ)^(m n+1)*(V*(a n)^3)^n*meshSum n (m n) (spacing n)) /
      virial n (m n) (a n)) Filter.atTop (nhds 1) := by sorry

end

section

variable {I X : Type} [DecidableEq I] [DecidableEq X] {b : I → Finset X} {E : Finset I}

theorem forest_cover (h : goodKernel b E) :
    ∃ A B, A ∪ B = E ∧ forest b A ∧ forest b B := by sorry

end

section

variable {I X : Type} [DecidableEq I] [DecidableEq X] {b : I → Finset X} {E : Finset I}

theorem cotrees (h : goodKernel b E) :
    ∃ A ∈ maximalForests b E, ∃ B ∈ maximalForests b E,
      Disjoint (E \ A) (E \ B) := by sorry

theorem symanzik_bound (h : goodKernel b E) {t : I → ℝ} (ht : ∀ i ∈ E, 0 < t i) :
    ∏ i ∈ E, min 1 (t i) ≤ (symanzik b E t)^2 := by sorry

end

section

variable {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]

theorem density_integrable {b : I → Finset X} (h : goodKernel b univ) :
    IntegrableOn (density b) (octant I) volume := by sorry

end

theorem correction_limit (p : ℕ → ℝ) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (h : walkEstimate p c K) :
    ∃ D : ℝ, D < 0 ∧ Tendsto (walkCorrection p c) atTop (nhds D) ∧
      ∀ m, 0 ≤ walkCorrection p c m - D ∧
        walkCorrection p c m - D ≤ 2*(2*c+K)/√((m:ℝ)+2) := by sorry

theorem theta_evaluation : thetaIntegral = 2*π := by sorry

theorem theta_coefficient :
    ((5/3:ℝ)*√(10/π))^2 * thetaIntegral / (2 * (Nat.factorial 3 : ℝ)) = 125/27 := by sorry

section

variable {k m : ℕ} {q : ℝ}

theorem palette_sum (k : ℕ) (hm : 0 < m) (q : ℝ) :
    ∑ i, palette k m q i = 1 := by sorry

theorem palette_avoid (hq : 0 ≤ q) (hQ : q ≤ 1) (hm : 1 ≤ (m:ℝ)*(1-q))
    (F : Finset (Fin (k+m))) (hs : #F ≤ k) :
    q^#F ≤ ∑ i, if i ∉ F then palette k m q i else 0 := by sorry

end

section

variable {Y : Type} [LinearOrder Y] [Fintype Y]

theorem geometric_colour (D : Y → Finset Y) (hg : earlier D) {q : ℝ} {m : ℕ}
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hm : 1 ≤ (m:ℝ)*(1-q)) :
    q^(∑ i, #(D i)) ≤ colourMass (palette (Fintype.card Y) m q) D univ := by sorry

end

end SphereContributionsChallenge
