module

public import StarGap.QuantDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open StarGap
namespace StarGapChallenge

/-- Upper bound after summing the squares over all connecting pairs. -/
theorem starLoss {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : 0 < t) (ht' : t < 1) (P : Finset V → Prop) (hp : colors U P) :
    eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P ≤
      t^3 * (1-t)^(#U-3) *
        (-2 * (∑ F ∈ doubleTriples U P, h F) +
          (1 + 2 * (↑(#U-2) : ℝ) * (t / (1-t))) * ∑ F ∈ triples U P, (h F)^2) := by sorry

/-- The exact constant-tilt identity with the number of double triples left explicit. -/
theorem constantDelta {V : Type} (U : Finset V) (t ε : ℝ)
    (hm : 3 ≤ #U) (ht : t < 1) (P : Finset V → Prop) (hp : colors U P) :
    let k := (↑(#U-2) : ℝ)
    eventMass U.powerset (tilted U t (fun _ => ε)) P - eventMass U.powerset (atom U t) P =
      t^3 * (1-t)^(#U-3) *
        (#(goodPairs U P) * k * (1 + k * (t / (1-t))) * ε^2 -
          #(doubleTriples U P) * (2*ε + ε^2)) := by sorry

/-- A larger tilt on linked triples produces a first-order saving at those triples. -/
theorem linkedDelta {V : Type} (U : Finset V) (t D ξ : ℝ) (hm : 3 ≤ #U)
    (hd : (#U : ℝ) ≤ D) (ht : 0 < t) (ht' : t < 1)
    (P : Finset V → Prop) (hp : colors U P)
    (links : Finset (Finset V)) (hl : links ⊆ doubleTriples U P) :
    eventMass U.powerset (tilted U t (linkedTilt D ξ links)) P -
      eventMass U.powerset (atom U t) P ≤ t^3 * (1-t)^(#U-3) *
        (-2 * (#(doubleTriples U P) * (ξ / D) + #links * ξ) +
          (1 + 2 * (↑(#U-2) : ℝ) * (t / (1-t))) *
          (2*ξ^2 * ((#(goodPairs U P) : ℝ) / D + #links))) := by sorry

/-- The repair inequality averaged over exteriors, given the weight bound
on marked preimages. M is the number of connecting pairs, J twice the number
of double triples and L the number of linked connecting triples. -/
theorem squareMass {Ω V : Type} (S : Finset Ω) (w : Ω → ℝ)
    (choices : Ω → Finset V) (repair : Ω → V → Ω)
    (M J L : Ω → ℝ) (D C : ℝ) (hd : 6 ≤ D) (hc : 0 ≤ C)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hj : ∀ x ∈ S, 0 ≤ J x) (hl : ∀ x ∈ S, 0 ≤ L x)
    (hsize : ∀ x ∈ S, (D-3) * (M x - J x) ≤ #(choices x))
    (hrepair : ∀ x ∈ S, ∀ y ∈ choices x, repair x y ∈ S)
    (himage : ∀ z ∈ S, preimageWeight S w choices repair z ≤
      w z * (C * D * J z + C * D^2 * L z)) :
    (∑ x ∈ S, w x * M x) ≤ (2*C+1) * ∑ x ∈ S, w x * (J x + D * L x) := by sorry


/-- A tilt depending on a first round of sampling leaves the entire mixed
moment unchanged, including factors from that first round. -/
theorem conditionalProduct {Ω B V : Type} [Fintype B]
    (S : Finset Ω) (w g k : Ω → ℝ) (U : B → Finset V) (t : ℝ)
    (h : Ω → B → Finset V → ℝ)
    (hm : ∀ x, 3 ≤ #(U x)) (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ z ∈ S, ∀ x, ∀ F ∈ (U x).powerset, 0 < 1 + shift (U x) t (h z x) F)
    (P Q : B → Finset V) (hP : ∀ x, traversal (U x) (P x))
    (hQ : ∀ x, traversal (U x) (Q x)) :
    let W := fun z x => tilted (U x) t (h z x)
    let Y := fun (R : B → Finset V) z (X : B → Finset V) =>
      ∏ x, localVar (U x) t (h z x) (R x) (X x)
    twoStage S w U W (fun z X => g z * Y P z X) = ∑ z ∈ S, w z * g z ∧
    twoStage S w U W (fun z X => g z * Y P z X * (k z * Y Q z X)) =
      (∑ z ∈ S, w z * (g z * k z)) * (t⁻¹)^(∑ x, #(P x ∩ Q x)) := by sorry

end StarGapChallenge
