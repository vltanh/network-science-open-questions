module

public import MarkedSkeleton.Numerator

public section
open Finset Function
open MarkedSkeleton
open scoped Classical

namespace MarkedSkeletonChallenge

theorem eraseLoops {n : ℕ} {C : Finset (Fin n)} (h : C.Nonempty) :
    ∑ g ∈ C.powerset, (-1 : ℤ)^g.card = 0 := by
  exact MarkedSkeleton.eraseLoops h

theorem erasePair {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    ∑ p : Equiv.Perm (Fin n), (Equiv.Perm.sign p : ℤ) = 0 := by
  exact MarkedSkeleton.erasePair h

theorem restore {α : Type*} (p : Option α × List α) :
    toggle (toggle p) = p ∧
    (toggle p).1.toList ++ (toggle p).2 = p.1.toList ++ p.2 ∧
    (p ≠ (none, []) → (-1 : ℤ)^(toggle p).2.length = -((-1 : ℤ)^p.2.length)) := by
  exact MarkedSkeleton.restore p

theorem support (n e : ℕ) :
    PowerSeries.subst (PowerSeries.X * packet) (active n e) * ghosts^n = PowerSeries.X^e := by
  exact MarkedSkeleton.support n e

theorem marking {n : ℕ} (hn : 0 < n) (k r : ℕ) :
    PowerSeries.coeff (r + 1 - k) (packet^(n + k - 1) * ghosts^n) =
      ∑ q ∈ range (r + 1 - k + 1), (n.choose q : ℚ) * mass r k q := by
  exact MarkedSkeleton.marking hn k r

theorem regroup {n e : ℕ} (hn : 0 < n) (he : n ≤ e+1) (r : ℕ) :
    (if n+r = e then (1 : ℚ) else 0) =
      ∑ k ∈ range (r+2), PowerSeries.coeff (n+k-1) (active n e) *
        ∑ q ∈ range (r + 1 - k + 1), (n.choose q : ℚ) * mass r k q := by
  exact MarkedSkeleton.regroup hn he r

theorem noUnmarkedCycle {r : ℕ} (hr : 0 < r) : mass r 1 0 = 0 := by
  exact MarkedSkeleton.noUnmarkedCycle hr

theorem cap {r k v : ℕ} (M : Finset (Fin v)) (d : Fin v → ℕ)
    (hv : 0 < v) (hk : k + M.card ≤ r + 1) (hs : 2 ≤ k ∨ 0 < M.card)
    (hd : (∑ i, d i) = 2 * (v+k-1))
    (hm : 1 < v → ∀ i, 1 ≤ d i) (hu : ∀ i ∉ M, 3 ≤ d i) :
    (k, M.card, v) ∈ regular r := by
  exact MarkedSkeleton.cap M d hv hk hs hd hm hu

theorem alternating {m : ℕ} (hm : 0 < m) : shifted m < 0 := by
  exact MarkedSkeleton.alternating hm

theorem cancellation {r : ℕ} (hr : 0 < r) (A : Index → ℚ) :
    (∀ z : ℚ, 1+z ≠ 0 → assembled r A z = (numerator r A).eval z / (1+z)^2) ∧
    (numerator r A).natDegree ≤ 3*r+2 ∧
    (numerator r A).eval (-1) = -mass r 0 0 / 2 ∧
    0 < (-1 : ℚ)^(r+1) * (numerator r A).eval (-1) := by
  exact MarkedSkeleton.cancellation hr A

end MarkedSkeletonChallenge
