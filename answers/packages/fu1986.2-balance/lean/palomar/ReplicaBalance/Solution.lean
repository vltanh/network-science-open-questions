module

public import ReplicaBalance.Pressure

public section
open Finset Function
open ReplicaBalance
open scoped Classical

namespace ReplicaBalanceChallenge

theorem collision {k : ℕ} {x : GroupRing k} (hx : symmetric x) :
    0 ≤ ct (x^2) := by
  exact ReplicaBalance.collision hx

theorem comparison {m k : ℕ} {w u : GroupRing k} (hw : symmetric w) (hu : symmetric u)
    (h : ct (w * u^(2*m-1)) = ct (u^(2*m))) : ct (u^(2*m)) ≤ ct (w^(2*m)) := by
  exact ReplicaBalance.comparison hw hu h

theorem trace_ct {k : ℕ} (w : Spin k → ℝ) (n : ℕ) :
    restricted n w = ct (inventory w ^ n) := by
  exact ReplicaBalance.trace_ct w n

theorem count_balanced (m : ℕ) :
    (univ.filter fun s : Spin (2*m) => balanced s).card = m.centralBinom := by
  exact ReplicaBalance.count_balanced m

theorem uniform (k m : ℕ) (a : ℝ) :
    restricted (2*m) (fun _ : Spin k => a) =
      central m ^ k * full (2*m) (fun _ : Spin k => a) := by
  exact ReplicaBalance.uniform k m a

theorem extremal {k : ℕ} (w : Spin k → ℝ) (hw : ∀ s, w (flip s) = w s) (m : ℕ) :
    central m ^ k * full (2*m) w ≤ restricted (2*m) w := by
  exact ReplicaBalance.extremal w hw m

theorem replica {k : ℕ} (Q : Fin k → Fin k → ℝ) (m : ℕ) :
    0 ≤ Real.log (full (2*m) (site Q)) - Real.log (restricted (2*m) (site Q)) ∧
    Real.log (full (2*m) (site Q)) - Real.log (restricted (2*m) (site Q)) ≤
      k * Real.log (2*m+1 : ℝ) := by
  exact ReplicaBalance.replica Q m

theorem transport (m : ℕ) :
    (∀ x y : Spin (2*m), 0 ≤ channel x y) ∧
    (∀ x : Spin (2*m), ∑ y, channel x y = 1) ∧
    (∀ y : Spin (2*m), central m * ∑ x, channel x y = if balanced y then 1 else 0) := by
  exact ReplicaBalance.transport m

theorem contraction {m : ℕ} (hm : 0 < m) :
    ∃ ρ : ℝ, ∀ Q : Fin (2*m) → Fin (2*m) → ℝ, (∀ i, Q i i = 0) →
      ∀ s, smooth (quadratic Q) s = ρ * quadratic Q s := by
  exact ReplicaBalance.contraction hm

theorem gauge_bound {m : ℕ} (H : Spin (2*m) → ℝ) :
    Real.log (central m * partition (smooth H)) ≤
      avg (fun θ => Real.log (sectionSum H θ)) ∧
    avg (fun θ => Real.log (sectionSum H θ)) ≤
      Real.log (central m * partition H) := by
  exact ReplicaBalance.gauge_bound H

theorem pressure {m : ℕ} (hm : 0 < m) (Q : Fin (2*m) → Fin (2*m) → ℝ)
    (hq : ∀ i, Q i i = 0) {M : ℝ} (hp : 0 ≤ M) (hM : ∀ s, quadratic Q s ≤ M) :
    0 ≤ Real.log (central m * partition (quadratic Q)) -
      avg (fun θ => Real.log (sectionSum (quadratic Q) θ)) ∧
    (2*m : ℝ) * (Real.log (central m * partition (quadratic Q)) -
      avg (fun θ => Real.log (sectionSum (quadratic Q) θ)))^2 ≤ 4*M^2 := by
  exact ReplicaBalance.pressure hm Q hq hp hM

end ReplicaBalanceChallenge
