module

public import GreedyPeel.Profile

public section
open Finset
open GreedyPeel
open scoped Classical

namespace GreedyPeelChallenge

theorem insertion {V : Type} [DecidableEq V] (E : V → V → ℝ) (S W : Finset V) (v : V)
    (hn : ∀ x y, 0 ≤ E x y) (hs : ∀ x y, E x y = E y x)
    (hz : E v v = 0) (hw : W ⊆ S) (hv : v ∉ S)
    (hm : ∀ x ∈ S, degree E S v ≤ degree E (insert v S) x) :
    let d := degree E S v
    let p := degree E W v
    let C := volume E S W
    ((W.card : ℝ)-1)*d ≤ C ∧
    volume E (insert v S) W = C + p ∧
    volume E (insert v S) (insert v W) ≤ C + 2*d ∧
    volume E (insert v S) (insert v S) = volume E S S + 2*d := by
  exact GreedyPeel.insertion E S W v hn hs hz hw hv hm

theorem stepCounts (i a b j : ℕ) (hi : 1 < i) (ha : a < i) (hb : b < i) (hs : a+1 = i → b = 0)
    (hlo : j*(i-1) ≤ a*i+b) (hhi : a*i+b < (j+1)*(i-1)) :
    (j = a ∧ j < i-b) ∨ (j = a+1 ∧ i-b ≤ j ∧ j ≤ i) := by
  exact GreedyPeel.stepCounts i a b j hi ha hb hs hlo hhi

theorem domination (k : ℝ) (q r : ℕ → ℝ) (j d : ℕ → ℕ) (N : ℕ)
    (hm : maximal k q j N) (hl : legal k r d N) (he : r 0 ≤ q 0) :
    (∀ t ≤ N, r t ≤ q t) ∧ ∀ t < N, d t ≤ j t := by
  exact GreedyPeel.domination k q r j d N hm hl he

theorem low (k : ℝ) (q : ℕ → ℝ) (j : ℕ → ℕ) (N : ℕ)
    (hm : maximal k q j N) (hj : j 0 ≤ 1) : j N ≤ j 0 := by
  exact GreedyPeel.low k q j N hm hj

theorem envelope (k : ℝ) (q : ℕ → ℝ) (j : ℕ → ℕ) (N : ℕ)
    (hm : maximal k q j N) (hj : 2 ≤ j 0) :
    let a := phase (k-1) (q 0) (j 0)
    let b := phase (k+N-1) (q N) (j N)
    2 ≤ j N ∧ 0 < a ∧ a ≤ b ∧ b + 2/j N ≤ a + 2/j 0 ∧
      ((j N : ℝ)-1)*a ≤ k+N-1 ∧ k+N-1 ≤ (j N : ℝ)*(a + 2/j 0) := by
  exact GreedyPeel.envelope k q j N hm hj

theorem outside (w C d p : ℕ → ℝ) (N : ℕ) (hc : charge w C d p N) :
    let B := (C 0 + ∑ t ∈ range N, p t)/(w 0*(w 0-1))
    C N ≤ w N*(w N-1)*B ∧ ∀ t < N, d t ≤ w N*B := by
  exact GreedyPeel.outside w C d p N hc

theorem restart (m s w C b p : ℝ) (hm : 0 < m) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hw : w = m-s) (hw' : m ≤ 2*w)
    (hw'' : m ≤ 3*(w-1)) (hc : C ≤ m*(m-1)*b+2*m) :
    (C+p)/(w*(w-1)) ≤ b + (12*m + 12*m*s*b + 6*p)/m^2 := by
  exact GreedyPeel.restart m s w C b p hm hs hb hp hw hw' hw'' hc

theorem cap (k D : ℕ) (a : ℕ → ℝ) (ha : ∀ i < k, a i ≤ min (i : ℝ) D)
    (hD : D ≤ k) :
    let v := (k : ℝ)*D-(D : ℝ)*(D+1)/2
    (∑ i ∈ range k, min (i : ℝ) D) = v ∧ (∑ i ∈ range k, a i) ≤ v := by
  exact GreedyPeel.cap k D a ha hD

theorem interval (h t b : ℝ) (hh : 1 ≤ h) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let z := (h+1)*(h+2*t)/(h+t)
    gain b (h+t)/z ≤ max (gain b h/(h+1)) (gain b (h+1)/(h+2)) := by
  exact GreedyPeel.interval h t b hh ht ht'

theorem threshold (h b : ℝ) (hh : 1 ≤ h) :
    gain b h/(h+1) ≤ gain b (h+1)/(h+2) ↔ h^2+3*h+1 ≤ b := by
  exact GreedyPeel.threshold h b hh

end GreedyPeelChallenge
