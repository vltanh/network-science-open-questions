module

public import StarGap.IncidenceDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open StarGap
namespace StarGapChallenge

/-- Probability of opening a prescribed subset under the independent law. -/
theorem atomCylinder {V : Type} (U e : Finset V) (t : ℝ) (he : e ⊆ U) :
    (∑ S ∈ U.powerset, atom U t S * hit (e ⊆ S)) = t ^ #e := by sorry

/-- Normalization and the exact first and mixed moments in Lemma `lem:gram`. -/
theorem starGram {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ S ∈ U.powerset, 0 < 1 + shift U t h S)
    (e f : Finset V) (he : traversal U e) (hf : traversal U f) :
    (∑ S ∈ U.powerset, tilted U t h S) = 1 ∧
    (∑ S ∈ U.powerset, tilted U t h S * localVar U t h e S) = 1 ∧
    (∑ S ∈ U.powerset, tilted U t h S *
      (localVar U t h e S * localVar U t h f S)) = (t⁻¹)^#(e ∩ f) := by sorry

/-- Exact connection change for any increasing event false on the empty set.
See `eq:delta`. -/
theorem starDelta {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : t < 1)
    (P : Finset V → Prop) (hp : increasing P) (h0 : ¬ P ∅) :
    eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P =
      t^3 * (1-t)^(#U-3) *
      ((∑ F ∈ (U.powersetCard 3).filter P,
          (-2 * ((multiplicity U P F : ℝ) - 1) * h F + (h F)^2)) +
        t / (1-t) * ∑ e ∈ goodPairs U P, (∑ F ∈ fan U e, h F)^2) := by sorry

/-- Exact signed second moment comparison for arbitrary shared pieces.
See `lem:transfer`. -/
theorem signedTransfer {Ω I C : Type} [Fintype I] (S : Finset Ω)
    (w : Ω → ℝ) (A : Ω → Prop) (a : I → ℝ) (Y : I → Ω → ℝ)
    (parts : I → Finset C) (len : C → ℕ) (price : C → ℝ) (T : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (ha : ∑ i, a i = 1)
    (hmean : ∀ i, ∑ x ∈ S, w x * Y i x = 1)
    (hjoint : ∀ i j, ∑ x ∈ S, w x * (Y i x * Y j x) = overlapCost parts price i j)
    (hsupp : ∀ x ∈ S, ¬ A x → ∀ i, Y i x = 0)
    (ht : 0 < T) (hprice : ∀ c, 0 < price c * T ^ len c ∧ price c * T ^ len c ≤ 1) :
    1 ≤ eventMass S w A *
      energy a T (fun i j => ∑ c ∈ parts i ∩ parts j, len c) := by sorry

/-- A uniform strict comparison for the finite square condition. -/
theorem squareGap (D : ℕ) (p : ℝ) (hD : 3 ≤ D) (hp : 0 < p) (hp' : p < 1) :
    ∃ r t : ℝ, 0 < r ∧ r < p ∧ p < t ∧ t < 1 ∧ squareBound D r t := by sorry

/-- Endpoint sampling costs at most the two factors associated with a witness. -/
theorem restoreTerminals {V B C : Type} [Fintype B] (U : B → Finset V)
    (R : Finset V) (Z : Finset C) (f : C → V) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r^2 * connectProb U (· ∈ R) (· ∈ Z.image f) r ≤ terminalProb U R Z f r := by sorry

/-- Signed connection estimate on arbitrary finite regions of an abelian double cover. -/
theorem cayleyGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ r t : ℝ, 0 < r ∧ r < p ∧ p < t ∧ t < 1 ∧
      ∀ (Λ : Finset G), 0 ∉ Λ →
      ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C) (a : I → ℝ),
      (∀ i, regionTrace N Λ (P i)) → ∑ i, a i = 1 →
      r^2 ≤ regionProb N Λ r * energy a t (contacts P extra) := by sorry

/-- For any rate below t and common multiplier, a finite region obstructs every law.
No consistency between the laws on different regions is required. -/
theorem cayleyTailGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hsub : ∀ r : ℝ, 0 < r → r < p → ∀ ε : ℝ, 0 < ε →
      ∃ Λ : Finset G, 0 ∉ Λ ∧ regionProb N Λ r < ε) :
    ∃ t : ℝ, p < t ∧ t < 1 ∧
      ∀ θ K : ℝ, 0 < θ → θ < t → 0 < K →
      ∃ Λ : Finset G, 0 ∉ Λ ∧
        ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C)
        (a : I → ℝ), (∀ i, regionTrace N Λ (P i)) → (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
        ¬ tailControl a (contacts P extra) θ K := by sorry

end StarGapChallenge
