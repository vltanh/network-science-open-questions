module

public import Pendant.Moment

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

end PendantChallenge
