module

public import TraceSums.Extraction

public section
open Finset
open TraceSums
open scoped Classical

namespace TraceSumsChallenge

theorem survivalMono {V : Type} [Fintype V] (P : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y ≤ 1)
    (x : V) : (∀ n, 0 ≤ survival P n x) ∧ Antitone (fun n => survival P n x) := by
  exact TraceSums.survivalMono P hp hs x

theorem loss {V : Type} [Fintype V] [Nonempty V] (P : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y ≤ 1)
    (h : ∀ x, ∃ y, Relation.ReflTransGen (fun a b => 0 < P a b) x y ∧
      ∑ z, P y z < 1) :
    ∃ L : ℕ, 0 < L ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ j n x, survival P (L*j+n) x ≤ r^j := by
  exact TraceSums.loss P hp hs h

theorem subdividing {V : Type} (s : Finset V) (m l : V → ℕ)
    (h : ∀ i ∈ s, 2 ≤ m i) :
    2 * ∑ i ∈ s, l i ≤ ∑ i ∈ s, m i * l i := by
  exact TraceSums.subdividing s m l h

theorem weightedCost (q ρ R : ℝ) (m k a : ℕ)
    (hq : 0 ≤ q) (hr : 0 ≤ ρ) (hR : 1 ≤ R)
    (hs : q ≤ R^2) (ht : ρ ≤ R) (ha : m + 2*a ≤ k) :
    ρ^m * q^a ≤ R^k := by
  exact TraceSums.weightedCost q ρ R m k a hq hr hR hs ht ha

theorem normalBound {V : Type} (W : ℕ → Finset V) (u : ℕ → V → ℝ)
    (C ρ R : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ ρ) (hR : 0 ≤ R) (ht : ρ*R < 1)
    (hw : ∀ n, ((W n).card : ℝ) ≤ C*ρ^n)
    (hu : ∀ n x, x ∈ W n → |u n x| ≤ C*R^n) :
    Summable (fun n => ∑ x ∈ W n, |u n x|) := by
  exact TraceSums.normalBound W u C ρ R hC hr hR ht hw hu

theorem squareTest (P : Polynomial ℝ) (a : ℝ)
    (h : Filter.Tendsto (fun m : ℕ => P.eval ((m:ℝ)^2) - a)
      Filter.atTop (nhds 0)) : P = Polynomial.C a := by
  exact TraceSums.squareTest P a h

theorem identify (S : ℕ → Polynomial ℝ) (c : ℝ)
    (h : ∀ r, Filter.Tendsto (sample S c r) Filter.atTop (nhds 0)) (i : ℕ) :
    S i = Polynomial.C (if i = 0 then c else 0) := by
  exact TraceSums.identify S c h i

theorem normalize (S : ℕ → Polynomial ℝ) (q : ℝ) (hq : 0 < q)
    (h : ∀ r, Filter.Tendsto (sample S ((q+1)/q) r) Filter.atTop (nhds 0))
    (i : ℕ) :
    Polynomial.C (q/(q+1)) * S i = if i = 0 then 1 else 0 := by
  exact TraceSums.normalize S q hq h i

end TraceSumsChallenge
