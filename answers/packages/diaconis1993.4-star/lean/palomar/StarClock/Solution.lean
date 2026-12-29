module

public import StarClock.Clocks

public section
open Finset
open StarClock
open scoped Classical

namespace StarClockChallenge

theorem flat {V : Type} [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ)
    (f g : Finset V → ℝ) (hn : Fintype.card V = k+l)
    (hu : Upper k β f g) (hd : Lower k l D β f g)
    (h : (k:ℝ)*(l-1) < (k+1:ℝ)*β*(D*β-(D-l))) :
    ∀ A B : Finset V, A.card = k+1 → B.card = k+1 → f A = f B := by
  exact StarClock.flat k l D β f g hn hu hd h

theorem exclude {V : Type} [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ)
    (hn : Fintype.card V = k+l) (hl : 0 < l) (hD : (l:ℝ) < D)
    (hp : 0 < β) (ht : 0 < D*β-(D-l))
    (h : (k:ℝ)*(l-1) < (k+1:ℝ)*β*(D*β-(D-l)))
    (hm : Mode V k l D β) : β = 1 := by
  exact StarClock.exclude k l D β hn hl hD hp ht h hm

theorem attain (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ)
    (hn : Fintype.card V = k+l) (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < β) (he : (k+1:ℝ)*β*(D*β-(D-l)) = (k:ℝ)*(l-1)) :
    Mode V k l D β := by
  exact StarClock.attain V k l D β hn hk hl hp he

theorem rootFacts (k l D : ℝ) (hk : 0 < k) (hl : 1 ≤ l) (hD : l < D) :
    let b := root k l D
    0 < b ∧ 0 ≤ D*b-(D-l) ∧ b < 1 ∧
      (k+1)*b*(D*b-(D-l)) = k*(l-1) ∧
      (k+1)*(1-b)*(D+l-D*(1-b)) = k+l := by
  exact StarClock.rootFacts k l D hk hl hD

theorem exactSecond (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D : ℝ)
    (hn : Fintype.card V = k+l) (hk : 0 < k) (hl : 0 < l) (hD : (l:ℝ) < D) :
    Second V k l D (root k l D) := by
  exact StarClock.exactSecond V k l D hn hk hl hD

theorem degreeGap (k l : ℝ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let δ := 1-root k l (l+2*k)
    1/(2*(k+1)) < δ ∧ δ ≤ 1/(2*k+1) ∧ (δ = 1/(2*k+1) ↔ l = 1) := by
  exact StarClock.degreeGap k l hk hl

theorem particleGap (k l : ℝ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let δ := 1-root k l ((k+1)*(k+l))
    1/((k+1)*(k+2)) < δ ∧ δ ≤ 1/(k+1)^2 ∧ (δ = 1/(k+1)^2 ↔ l = 1) := by
  exact StarClock.particleGap k l hk hl

end StarClockChallenge
