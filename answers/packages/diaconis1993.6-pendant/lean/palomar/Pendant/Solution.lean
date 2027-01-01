module

public import Pendant.RayleighGap
public import Pendant.Proposal
public import Pendant.Transition
public import Pendant.Chains
public import Pendant.OneBody
public import Pendant.Tensor
public import Pendant.Slices
public import Pendant.Averaged
public import Pendant.Dense
public import Pendant.WeightedCut
public import Pendant.AllUpper
public import Pendant.AllDegrees
public import Pendant.Sharp

public section
open Finset
open Pendant
open scoped Classical

namespace PendantChallenge

theorem transfer {X Y : Type} (v u : X → ℝ → ℝ) (e : X → ℝ)
    (w z : Y → ℝ → ℝ) (E : Y → ℝ) (s D a : ℝ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hD : 0 < D)
    (hv : ∀ f c, s * u f c ≤ v f c) (hw : ∀ f c, w f c ≤ D * z f c)
    (h : ∀ b : ℝ, Controls u e b → Controls z E b)
    (hg : Controls v e a) : Controls w E (s*a/D) := by
  exact Pendant.transfer v u e w z E s D a ha hs hD hv hw h hg

theorem cliqueIdentity {V : Type} [Fintype V] (g : V → ℝ) (c : ℝ)
    (hc : ∑ i, (g i - c) = 0) :
    (∑ i, ∑ j, (g i - g j)^2) / 2 = (Fintype.card V : ℝ) * ∑ i, (g i - c)^2 := by
  exact Pendant.cliqueIdentity g c hc

theorem fastWalk {V : Type} [Fintype V] (H : Finset V) (t : ℝ)
    (ht : 1 ≤ t) (hm : t^2 ≤ (Fintype.card V : ℝ)) :
    Controls (walkMass H) (walkEnergy H) (t/(t+2)) := by
  exact Pendant.fastWalk H t ht hm

theorem layers (m k : ℕ) (hk : k < m) :
    (m.choose (k+1):ℝ)*(k+1) = m*((m-1).choose k:ℝ) ∧
    (m.choose k:ℝ)*(m-k) = m*((m-1).choose k:ℝ) := by
  exact Pendant.layers m k hk

theorem massBound {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (c : ℝ) :
    (k:ℝ)*(Fintype.card V - 1)*((Fintype.card V - 1).choose k : ℝ) ≤
      sliceMass H k (indicator V) c := by
  exact Pendant.massBound H k hk c

theorem cutValue {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ) :
    sliceEnergy H k (indicator V) = H.card*((Fintype.card V - 1).choose k : ℝ) := by
  exact Pendant.cutValue H k

theorem slowExclusion {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (b : ℝ) (hb : 0 ≤ b)
    (hg : Controls (sliceMass H k) (sliceEnergy H k) b) :
    b * k * (Fintype.card V - 1 : ℝ) ≤ H.card := by
  exact Pendant.slowExclusion H k hk b hb hg

theorem obstruction {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (t c : ℝ) (ht : 1 ≤ t)
    (hm : t^2 ≤ (Fintype.card V : ℝ)) (hc : 0 ≤ c)
    (h : ∀ a : ℝ, Controls (walkMass H) (walkEnergy H) a →
      Controls (sliceMass H k) (sliceEnergy H k) (c*a/(k+1))) :
    c*t*k*(Fintype.card V - 1 : ℝ) ≤ H.card*(t+2)*(k+1) := by
  exact Pendant.obstruction H k hk t c ht hm hc h

theorem noUniversal (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], M ≤ Fintype.card V →
      ∀ (h : V) (k : ℕ), 0 < k → k < Fintype.card V →
        Controls (walkMass {h}) (walkEnergy {h}) (1/3) ∧
        ¬ Controls (sliceMass {h} k) (sliceEnergy {h} k) (c*(1/3)/(k+1)) := by
  exact Pendant.noUniversal c hc

theorem fiber {V : Type} [Fintype V] (f g : V → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, f i ^ 2 = a^2) (hg : ∑ i, g i ^ 2 = b^2) :
    (a-b)^2 ≤ ∑ i, (f i - g i)^2 := by
  exact Pendant.fiber f g a b ha hb hf hg

theorem recenter {V : Type} [Fintype V] (d g : V → ℝ) (n b a c : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hvol : ∑ i, d i = n*b)
    (ha : ∑ i, g i = n*a) (hc : ∑ i, d i * (g i - c) = 0) :
    n * (∑ i, d i * (g i-a)^2) ≤ b * (∑ i, (d i)⁻¹) * ∑ i, d i * (g i-c)^2 := by
  exact Pendant.recenter d g n b a c hn hp hb hd hvol ha hc

theorem moment {V : Type} [Fintype V] (d g : V → ℝ) (n b s a c t u γ E : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hvol : ∑ i, d i = n*b)
    (ha : ∑ i, g i = n*a) (hc : ∑ i, d i * (g i - c) = 0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hγ : 0 < γ)
    (hr : s * (∑ i, (d i)⁻¹) = n*u^2)
    (hL : s*γ*(∑ i, g i^2) ≤ t^2*E)
    (hP : γ*(∑ i, d i*(g i-c)^2) ≤ E) :
    s*γ*(∑ i, d i*g i^2) ≤ b*(t+u)^2*E := by
  exact Pendant.moment d g n b s a c t u γ E hn hp hb hd hvol ha hc hs ht hu hγ hr hL hP

theorem attachmentControls {V : Type} [Fintype V] [DecidableEq V] (H : Finset V)
    (hH : H.Nonempty) (k : ℕ) (a : ℝ) :
    (attachment H).Connected ∧
    (Controls (vertexCost (attachment H)) (vertexEnergy (attachment H)) a ↔
      Controls (walkMass H) (walkEnergy H) a) ∧
    (Controls (exclusionCost (attachment H) (k+1)) (exclusionEnergy (attachment H) (k+1)) a ↔
      Controls (sliceMass H k) (sliceEnergy H k) a) := by
  exact Pendant.attachmentControls H hH k a

theorem graphFailure (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], M ≤ Fintype.card V →
      ∀ (h : V) (r : ℕ), 2 ≤ r → r ≤ Fintype.card V →
        let G := attachment {h}
        G.Connected ∧ Controls (vertexCost G) (vertexEnergy G) (1/3) ∧
          ¬ Controls (exclusionCost G r) (exclusionEnergy G r) (c/(3*r)) := by
  exact Pendant.graphFailure c hc

theorem occupation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) :
    vertexEnergy G (tagged r f) ≤ exclusionEnergy G r f ∧
    (∑ i, tagged r f i ^ 2) = r * (∑ A ∈ layer V r, f A ^ 2) ∧
    (∑ i, (G.degree i : ℝ) * tagged r f i ^ 2) = exclusionCost G r f 0 := by
  exact Pendant.occupation G r f

theorem refinedMoment {V : Type} [Fintype V] (d g : V → ℝ) (n b s M a c u γ r E : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hM : ∀ i, d i ≤ M) (hvol : ∑ i, d i = n*b)
    (ha : ∑ i, g i = n*a) (hc : ∑ i, d i * (g i - c) = 0)
    (hs : 0 < s) (hsM : s ≤ M) (hγ : 0 < γ) (hr : 2 ≤ r)
    (hu : s * (∑ i, (d i)⁻¹) = n*u^2)
    (hL : s*γ*(∑ i, g i^2) ≤ r*E)
    (hP : γ*(∑ i, d i*(g i-c)^2) ≤ E) :
    s*γ*(∑ i, d i*g i^2) ≤
      (s + b * (Real.sqrt (r - s/M) + Real.sqrt (u^2 - s/b))^2)*E := by
  exact Pendant.refinedMoment d g n b s M a c u γ r E hn hp hb hd hM hvol ha hc hs hsM hγ hr hu hL hP

theorem meanComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ D : ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hD : 0 < D) (hm : ∀ A ∈ layer V r, occupiedDegree G A ≤ r*D)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (max (s*γ/(r*D)) (s*γ/(averageDegree G * (Real.sqrt r + harmonicFactor G s)^2))) := by
  exact Pendant.meanComparison G r s γ D hr hn hs hd hD hm hγ hw

theorem refinedComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s M γ : ℝ) (hr : 2 ≤ r) (hn : r < Fintype.card V)
    (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hM : ∀ i, (G.degree i : ℝ) ≤ M)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r) (s*γ / refinedDenominator G s M r) := by
  exact Pendant.refinedComparison G r s M γ hr hn hs hd hM hγ hw

theorem regularComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (d γ : ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hd : 0 < d) (hreg : ∀ i, (G.degree i : ℝ) = d) :
    refinedDenominator G d d r = r*d ∧
      (Controls (vertexCost G) (vertexEnergy G) γ ↔
        Controls (exclusionCost G r) (exclusionEnergy G r) (γ / r)) := by
  exact Pendant.regularComparison G r d γ hr hn hd hreg

theorem blocked {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (f : Finset V → ℝ) :
    ∃ g : Finset V → V → ℝ, (∀ B i, i ∉ B → g B i = f (insert i B)) ∧
      (∑ B ∈ layer V k, vertexEnergy G (g B)) ≤
      (1 + 6*(k:ℝ)*(2*(k+1)+k*(k+1)^2)) * exclusionEnergy G (k+1) f := by
  exact Pendant.blocked G k f

theorem projection {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hf : ∑ A ∈ layer V r, f A = 0) :
    let F := linearPart r f
    let R := fun A => f A - F A
    let c := siteMean r f
    let b := siteCount V r / projectionScale V r
    (∑ i, c i) = 0 ∧ (∑ A ∈ layer V r, R A) = 0 ∧ (∀ i, siteTotal r R i = 0) ∧
    (∑ A ∈ layer V r, f A ^ 2) = (∑ A ∈ layer V r, F A ^ 2) + ∑ A ∈ layer V r, R A ^ 2 ∧
    (∑ A ∈ layer V r, F A ^ 2) = b * ∑ i, c i ^ 2 ∧
    exclusionEnergy G r f = exclusionEnergy G r F + exclusionEnergy G r R ∧
    exclusionEnergy G r F = b * vertexEnergy G c := by
  exact Pendant.projection G r f hr hn hf

theorem projectionBound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (s e γ a : ℝ)
    (hr : 0 < r) (hn : r < Fintype.card V) (hf : ∑ A ∈ layer V r, f A = 0)
    (ha : ∑ i ∈ H, siteMean r f i = H.card * a) (hs : 0 < s) (he : s ≤ e)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let θ := H.card * (e-s) / (Fintype.card V * s + H.card * (e-s))
    s*γ*((∑ A ∈ layer V r, f A ^ 2) +
      (r:ℝ)*(layer V r).card / projectionScale V r * θ * a^2) ≤ exclusionEnergy G r f := by
  exact Pendant.projectionBound G r f H s e γ a hr hn hf ha hs he hd hH hγ hw

theorem scalar {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (f : Finset V → ℝ) (H : Finset V) (a m : ℝ)
    (hr : 2 ≤ r) (hn : r < Fintype.card V) (hf : ∑ A ∈ layer V r, f A = 0)
    (ha : ∑ i ∈ H, siteMean r f i = H.card * a) :
    let h := (H.card:ℝ) / Fintype.card V
    h * (∑ A ∈ layer V r, ((A ∩ H).card : ℝ) * f A ^ 2) ≤
      ((r:ℝ) - 1) * (∑ A ∈ layer V r, f A ^ 2) +
      r*h^2*(layer V r).card*a^2 + h * ∑ A ∈ (layer V r).filter (· ⊆ H), (f A - m)^2 := by
  exact Pendant.scalar r f H a m hr hn hf ha

theorem concentration {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (e γ : ℝ)
    (hr : 0 < r) (hm : r < H.card) (he : 0 < e) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    ∃ z : ℝ, e*γ*(∑ A ∈ (layer V r).filter (· ⊆ H), (f A-z)^2) ≤
      extensionConstant r * exclusionEnergy G r f := by
  exact Pendant.concentration G r f H e γ hr hm he hH hγ hw

theorem highMass {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (e γ : ℝ) (hm : 0 < H.card)
    (he : 0 < e) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ)) (hl : ∀ i ∉ H, (G.degree i : ℝ) ≤ e)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let m := (H.card:ℝ)
    let n := (Fintype.card V:ℝ)
    exclusionCost G r f 0 ≤ n * (
      m/n * (∑ A ∈ layer V r, ((A ∩ H).card : ℝ) * f A ^ 2) +
      5*r*e/m * (∑ A ∈ layer V r, f A ^ 2) + (2+4*e/m)*exclusionEnergy G r f/(e*γ)) := by
  exact Pendant.highMass G r f H e γ hm he hH hl hγ hw

theorem finiteComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (H : Finset V) (s e γ : ℝ) (hr : 2 ≤ r) (hm : r < H.card)
    (hs : 0 < s) (he : s < e) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ)) (hl : ∀ i ∉ H, (G.degree i : ℝ) ≤ e)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let n := (Fintype.card V:ℝ)
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (n*finiteLoss r n H.card s e)) := by
  exact Pendant.finiteComparison G r H s e γ hr hm hs he hd hH hl hγ hw

theorem quantitative {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ : ℝ) (hr : 2 ≤ r) (hn : 16*r < Fintype.card V)
    (hs : 0 < s) (hs' : s ≤ (Fintype.card V:ℝ)/256) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let n := (Fintype.card V:ℝ)
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (n*((r:ℝ)-1+(24+80*r+extensionConstant r)*Real.sqrt (s/n)))) := by
  exact Pendant.quantitative G r s γ hr hn hs hs' hd hγ hw

theorem uniformComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ ρ : ℝ) (hr : 2 ≤ r) (hn : r < Fintype.card V)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hs : 1 ≤ s) (hs' : s ≤ Fintype.card V * ρ^5)
    (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (Fintype.card V * ((r:ℝ)-1) * (1+200*ρ))) := by
  exact Pendant.uniformComparison G r s γ ρ hr hn hρ hρ' hs hs' hd hγ hw

theorem sharp (n s r : ℕ → ℕ)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hs : Filter.Tendsto (fun i => (s i:ℝ)/n i) Filter.atTop (nhds 0))
    (hb : ∀ i, 1 ≤ s i ∧ s i < n i ∧ 2 ≤ r i ∧ r i < n i) :
    Filter.Tendsto (fun i => bestFactor (n i) (s i) (r i) /
      (((r i:ℝ)/(r i - 1))*((s i:ℝ)/(n i - 1)))) Filter.atTop (nhds 1) := by
  exact Pendant.sharp n s r hn hs hb

theorem octopus {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (x : V)
    (a : V → ℝ) (f : Finset V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hx : a x = 0) (hd : 0 < ∑ i, a i) :
    (∑ i, ∑ j, a i * a j * moveEnergy r f i j) ≤
      2 * (∑ i, a i) * (∑ i, a i * moveEnergy r f x i) := by
  exact Pendant.octopus r x a f ha hx hd

theorem additiveLift {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (r : ℕ) (g : V → ℝ) (hr : 0 < r) (hn : r < Fintype.card V) (hg : ∑ i, g i = 0) :
    let F := fun A : Finset V => ∑ i ∈ A, g i
    let b := projectionScale V r * siteCount V r
    (∑ A ∈ layer V r, F A) = 0 ∧
    (∑ A ∈ layer V r, F A^2) = b * (∑ i, g i^2) ∧
    weightedExclusion w r F = b * weightedVertex w g := by
  exact Pendant.additiveLift w r g hr hn hg

theorem reduction {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (x : V) (k : ℕ) (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i) :
    (∀ γ : ℝ, 0 ≤ γ → Controls vertexCounting (weightedVertex w) γ →
      Controls vertexCounting (weightedVertex (reducedRates w x)) γ) ∧
    ∀ f : Finset V → ℝ,
      weightedExclusion (reducedRates w x) (k+1) (fun A => f (includeRemaining x A)) +
      weightedExclusion (reducedRates w x) k (fun A => f (insert x (includeRemaining x A))) ≤
      weightedExclusion w (k+1) f := by
  exact Pendant.reduction w x k hw hsym

theorem weightedComparison {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (r : ℕ) (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hr : 0 < r) (hn : r < Fintype.card V) (γ : ℝ) :
    Controls vertexCounting (weightedVertex w) γ ↔
      Controls (exclusionCounting r) (weightedExclusion w r) γ := by
  exact Pendant.weightedComparison w r hw hsym hr hn γ

theorem oneBody {V : Type} [Fintype V] (G : SimpleGraph V)
    (s γ τ : ℝ) (hn : 0 < Fintype.card V) (hs : 0 ≤ s)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hγ : 0 ≤ γ)
    (hw : Controls (vertexCost G) (vertexEnergy G) γ) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    let a := (1-τ)*s*γ
    let b := τ*γ*(Fintype.card V - 1 : ℝ)
    ∃ u : V → ℝ, (∑ i, u i^2) = 1 ∧ ∀ g : V → ℝ,
      a*(∑ i, g i^2) - (a+b)*(∑ i, u i*g i)^2 ≤
        vertexEnergy G g - τ*γ*vertexCost G g 0 := by
  exact Pendant.oneBody G s γ τ hn hs hd hγ hw ht ht'

theorem tensor {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (u : V → ℝ) (f : Finset V → ℝ) (hr : 0 < r) (hu : ∑ i, u i^2 = 1)
    (hc : ∑ A ∈ layer V r, (∏ i ∈ A, u i) * f A = 0) :
    (∑ B ∈ layer V (r-1), (∑ i ∈ Bᶜ, u i * f (insert i B))^2) ≤
      ((r:ℝ)-1) * ∑ A ∈ layer V r, f A^2 := by
  exact Pendant.tensor r u f hr hu hc

theorem slices {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (a b t δ K : ℝ) (u : V → ℝ) (f : Finset V → ℝ) (g : Finset V → V → ℝ)
    (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hu : ∑ i, u i^2 = 1)
    (h : ∀ v : V → ℝ, a*(∑ i, v i^2) - (a+b)*(∑ i, u i*v i)^2 ≤
      vertexEnergy G v - t*vertexCost G v 0)
    (hc : ∑ A ∈ layer V r, (∏ i ∈ A, u i) * f A = 0)
    (hg : ∀ B ∈ layer V (r-1), ∀ i ∉ B, g B i = f (insert i B))
    (hK : (∑ B ∈ layer V (r-1), ∑ i ∈ B, (g B i)^2) ≤ K*∑ A ∈ layer V r, f A^2) :
    t*exclusionCost G r f 0 +
      (a-((r:ℝ)-1)*b-(a+b)*(δ*((r:ℝ)-1)+(1+1/δ)*K))*(∑ A ∈ layer V r, f A^2) ≤
      ∑ B ∈ layer V (r-1), vertexEnergy G (g B) := by
  exact Pendant.slices G r a b t δ K u f g hr ha hb ht hδ hu h hc hg hK

theorem averaged {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (s : ℝ) (hr : 2 ≤ r) (hs : 2*(r:ℝ) ≤ s)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) :
    ∃ g : Finset V → V → ℝ, (∀ B i, i ∉ B → g B i = f (insert i B)) ∧
      (∑ B ∈ layer V (r-1), ∑ i ∈ B, (g B i)^2) ≤
        (2*((r:ℝ)-1)*r/s) * ∑ A ∈ layer V r, f A^2 ∧
      (∑ B ∈ layer V (r-1), vertexEnergy G (g B)) ≤
        (1+2*(extensionConstant r-1)/s) * exclusionEnergy G r f := by
  exact Pendant.averaged G r f s hr hs hd

theorem denseComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ ρ : ℝ) (hr : 2 ≤ r) (hn : r < Fintype.card V)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hs : 64*(r:ℝ)^4 ≤ s*ρ^2)
    (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      ((1-4*ρ)/(1+ρ) * (s*γ/(s+((r:ℝ)-1)*(Fintype.card V-1:ℝ)))) := by
  exact Pendant.denseComparison G r s γ ρ hr hn hρ hρ' hs hd hγ hw

theorem weightedCut {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (b : ℝ) (hb : 0 ≤ b)
    (hg : Controls (sliceMass H k) (sliceEnergy H k) b) :
    let m := (Fintype.card V:ℝ)
    b * (H.card + k*(m-1)) * (m-1) ≤ H.card * m := by
  exact Pendant.weightedCut H k hk b hb hg

theorem sharpBounds (n s r : ℕ) (ρ : ℝ)
    (hb : 1 ≤ s ∧ s < n ∧ 2 ≤ r ∧ r < n)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hn : 64 ≤ n*ρ^11) :
    let R := bestFactor n s r / ((r:ℝ)*s/(s+((r:ℝ)-1)*(n-1)))
    (1-4*ρ)*(1-1/(n:ℝ))/(1+200*ρ) ≤ R ∧
      R ≤ (1+1/((n:ℝ)-2))^2*(1+2/Real.sqrt ((n:ℝ)-1)) := by
  exact Pendant.sharpBounds n s r ρ hb hρ hρ' hn

theorem sharpAll (n s r : ℕ → ℕ)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hb : ∀ i, 1 ≤ s i ∧ s i < n i ∧ 2 ≤ r i ∧ r i < n i) :
    Filter.Tendsto (fun i => bestFactor (n i) (s i) (r i) /
      ((r i:ℝ)*s i/(s i+((r i:ℝ)-1)*(n i-1)))) Filter.atTop (nhds 1) := by
  exact Pendant.sharpAll n s r hn hb

theorem chains {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (hG : G.Connected) (hr : 0 < r) (hn : r < Fintype.card V) :
    reversible univ (fun i => (G.degree i:ℝ)) (walkStep G) ∧
    reversible (layer V r) (occupiedDegree G) (exclusionStep G) ∧
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ gaps G r γ δ ∧
      (∀ a : ℝ, Controls (vertexCost G) (vertexEnergy G) a ↔ a ≤ γ) ∧
      (∀ a : ℝ, Controls (exclusionCost G r) (exclusionEnergy G r) a ↔ a ≤ δ) := by
  exact Pendant.chains G r hG hr hn

theorem spectralFailure (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], M ≤ Fintype.card V →
      ∀ (h : V) (r : ℕ), 2 ≤ r → r ≤ Fintype.card V →
        let G := attachment {h}
        G.Connected ∧ ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ gaps G r γ δ ∧ r*δ < c*γ := by
  exact Pendant.spectralFailure c hc

theorem spectralFactor (n s r : ℕ) (c : ℝ) (hr : 0 < r) (hn : r < n) :
    validFactor n s r c ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V = n →
      G.Connected → (∀ i, s ≤ G.degree i) → ∀ γ δ : ℝ, gaps G r γ δ → c*γ ≤ r*δ := by
  exact Pendant.spectralFactor n s r c hr hn

end PendantChallenge
