module

public import OddDiameter.Sharp

public section

open Finset OddDiameter
open scoped Classical

namespace OddDiameterChallenge

variable {m n k : ℕ}

theorem attain (hk : 2 ≤ k) (hm : 2*k+1 < m) :
    ∃ (W : Type) (_ : Fintype W) (A : W → Finset W),
      Fintype.card W = m ∧ (∀ a, a ∉ A a) ∧ Within A (2*k+1) ∧
      size A = m + (m-3)/k ∧ HasRun A k := by
  exact OddDiameter.attain hk hm

variable {V : Type*} [Fintype V] {G : V → Finset V} {x y b c w : V}

theorem run_bound (h : Budget G n) (hm : n < Fintype.card V) (hr : HasRun G k) :
    Fintype.card V ≤ (n-k) * excess G + k+1 := by
  exact OddDiameter.run_bound h hm hr

theorem terminal_comparison (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hbad : k * excess G + k+2 < Fintype.card V)
    (hs : ¬ HasRun G (k+1)) (hb : Run G x b k) (hc : Run G y c k) (he : c ≠ b)
    (hwf : Full G k w) (hxe : x ∈ G w) :
    fullCount G k c + (if c ∉ G b ∨ b ∈ G c then 1 else 0) ≤ fullCount G k b := by
  exact OddDiameter.terminal_comparison hk h hbad hs hb hc he hwf hxe

theorem either_run (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hm : 2*k+1 < Fintype.card V) (hr : HasRun G k ∨ HasRun (rev G) k) :
    Fintype.card V ≤ k * excess G + k+2 := by
  exact OddDiameter.either_run hk h hm hr

theorem short_gap (h : Budget G 5) (hl : ∀ a, a ∉ G a)
    (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2) :
    Fintype.card V + (branches G).card ≤ 2 * excess G + 4 + (branches (rev G)).card := by
  exact OddDiameter.short_gap h hl hs hr

theorem diameter_five (h : Budget G 5) (hl : ∀ a, a ∉ G a)
    (hm : 5 < Fintype.card V) : 3 * Fintype.card V ≤ 2 * size G + 4 := by
  exact OddDiameter.diameter_five h hl hm

theorem stability (hk : 2 ≤ k) (h : Budget G (2*k+1)) (T : ℕ) :
    ∃ S, (Packing G k S ∨ Packing (rev G) k S) ∧ k * S.card ≤ Fintype.card V ∧
      T * (2*Fintype.card V + excess G) ≤
        T * (2*k*excess G + 2*moore T (2*k+1) + S.card) + (2*k+1)*excess G := by
  exact OddDiameter.stability hk h T

theorem no_run_gap (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hs : ¬ HasRun G k) (hr : ¬ HasRun (rev G) k) :
    2*(2*k+2)*Fintype.card V + excess G ≤
      2*(2*k+2)*(k*excess G + moore (2*k+2) (2*k+1)) := by
  exact OddDiameter.no_run_gap hk h hs hr

theorem large_no_run (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hb : 2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V)
    (ha : ¬ (HasRun G k ∨ HasRun (rev G) k)) :
    Fintype.card V ≤ k * excess G := by
  exact OddDiameter.large_no_run hk h hb ha

theorem eventual (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hm : 2*k+1 < Fintype.card V)
    (hb : 2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V) :
    Fintype.card V ≤ k * excess G + k+2 := by
  exact OddDiameter.eventual hk h hm hb

theorem optimum (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hl : ∀ a, a ∉ G a)
    (hm : 2*k+1 < Fintype.card V)
    (hr : k = 2 ∨ HasRun G k ∨ HasRun (rev G) k ∨
      2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V) :
    Fintype.card V + (Fintype.card V - 3)/k ≤ size G := by
  exact OddDiameter.optimum hk h hl hm hr

theorem optimal_runs (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hb : 2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V)
    (hp : size G ≤ Fintype.card V + (Fintype.card V - 3)/k) :
    (HasRun G k ∨ HasRun (rev G) k) ∧ ¬ HasRun G (k+2) ∧ ¬ HasRun (rev G) (k+2) := by
  exact OddDiameter.optimal_runs hk h hb hp

end OddDiameterChallenge
