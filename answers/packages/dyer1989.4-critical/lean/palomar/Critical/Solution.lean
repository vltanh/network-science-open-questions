module

public import Critical.Threshold

public section
open Finset
open Critical
open scoped Classical

namespace CriticalChallenge

theorem equalPair (B : ℕ) :
    (∑ i ∈ range (B+1), (2*((i : ℝ)+1)/(((B : ℝ)+1)*((B : ℝ)+2)))^2) =
      2*(2*(B : ℝ)+3)/(3*((B : ℝ)+1)*((B : ℝ)+2)) := by
  exact Critical.equalPair B

theorem fibres (X Y : Type) [Fintype X] [Fintype Y] (g : X → Y)
    (p : X → ℝ) (q : Y → ℝ) (S : Finset X) (r : ℝ) (N : ℕ)
    (hq : ∀ y, 0 ≤ q y) (hs : ∑ y, q y ≤ 1) (hr : 0 ≤ r)
    (hp : ∀ x ∈ S, p x ≤ r * q (g x))
    (hn : ∀ y, #(S.filter fun x => g x = y) ≤ N) :
    ∑ x ∈ S, p x ≤ N * r := by
  exact Critical.fibres X Y g p q S r N hq hs hr hp hn

theorem survives (I : Type) (F : I → Fin 3 → Finset (Finset I))
    (U S : Finset I) (h : supports F S) (hs : S ⊆ U)
    (i : I) (j : Fin 3) (hf : ∀ e ∈ F i j, ¬ e ⊆ U) :
    S ⊆ U.erase i := by
  exact Critical.survives I F U S h hs i j hf

theorem contraction (u : ℕ → ℝ) (hp : ∀ n, 0 ≤ u n)
    (hi : u 0 ≤ 1/4) (h : ∀ n, u (n+1) ≤ 16 * u n ^ 4) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  exact Critical.contraction u hp hi h

theorem touches (I E : Type) (R : Finset I) (P : Finset E) (a b : E → I → ℝ)
    (he : ∀ e ∈ P, #(rows R a b e) ≤ 3)
    (hp : ∀ i ∈ R, projects P a b i 1 0 ∧ projects P a b i 0 1) :
    2 * #R ≤ 3 * #P := by
  exact Critical.touches I E R P a b he hp

theorem pivotBound (Y : Type) (B k d t : ℕ) (hd : d+t = 2*k)
    (A : (Fin t → ℝ) → Y) (ha : Function.Injective A)
    (v : (Fin d → Fin (B+1)) → Y)
    (S : Finset ((Fin d → Fin (B+1)) × (Fin t → Fin (B+1))))
    (h : ∀ x ∈ S, A (fun i => ((x.2 i).val : ℝ)) = v x.1) :
    #S * (B+1)^t ≤ (B+1)^(2*k) := by
  exact Critical.pivotBound Y B k d t hd A ha v S h

theorem smallSet (z C : ℝ) (k t : ℕ) (hz : 0 < z) (hu : z ≤ 1)
    (hc : 1 ≤ C) (hl : 2*k ≤ 3*t) (ht : t ≤ 2*k) :
    ((C*z^2)^t / z^k)^3 ≤ (C^6*z)^k := by
  exact Critical.smallSet z C k t hz hu hc hl ht

theorem treeEnergy (D : Type) [Fintype D] (x : D → ℝ) (y z : D → ℝ)
    (h : ∀ i, x i = y i + z i) :
    (∑ i, x i ^ 2) ≤ 2 * ∑ i, (y i ^ 2 + z i ^ 2) := by
  exact Critical.treeEnergy D x y z h

theorem traceBound (I : Type) [Fintype I] (p q : I → ℝ)
    (s ε : ℝ) (he : 0 ≤ ε) (E D : Finset I) (hd : Disjoint E D)
    (h : ∀ i, p i ≤ 1 ∧ q i ≤ 1)
    (hu : ∀ i ∉ E, p i ≤ 1/2+ε ∧ q i ≤ 1/2+ε)
    (hl : ∀ i ∈ D, p i ≤ 1/2-s ∨ q i ≤ 1/2-s)
    (ht : (Fintype.card I : ℝ) ≤ ∑ i, (p i + q i)) :
    s * D.card ≤ 2 * ε * Fintype.card I + E.card := by
  exact Critical.traceBound I p q s ε he E D hd h hu hl ht

theorem entropyPeak (u x : ℝ) (hu : 1/2 < u) (hv : u < 1)
    (he : Real.log (1-u) = -2*u) (hx : 0 ≤ x) (hy : x ≤ 1) :
    rate x ≤ x * Real.log (u*(1-u)) := by
  exact Critical.entropyPeak u x hu hv he hx hy

end CriticalChallenge
