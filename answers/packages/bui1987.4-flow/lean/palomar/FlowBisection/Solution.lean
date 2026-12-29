module

public import FlowBisection.Repair

public section
open Finset
open FlowBisection
open scoped Classical

namespace FlowBisectionChallenge

theorem noRadius {V : Type} (D : V → V → ℕ) (d b : ℕ)
    (hg : Geodesic D) (hD : ∀ u v, D u v ≤ 4)
    (hw : d*(d+1) < b) (r : ℕ) : ¬ Necessary D d b r := by
  exact FlowBisection.noRadius D d b hg hD hw r

theorem powerFamily {V : Type} (D : V → V → ℕ) (m : ℕ)
    (hm : 2 ≤ m) (hg : Geodesic D) (hD : ∀ u v, D u v ≤ 4)
    (r : ℕ) : ¬ Necessary D (m^4) (m^9) r := by
  exact FlowBisection.powerFamily D m hm hg hD r

theorem histories (C : ℕ → ℕ) (A B : ℕ) (hB : 0 < B)
    (h : 2*B ≤ A) (k : ℕ)
    (hs : ∀ i, i < k → A*C i ≤ B*C (i+1)) : 2^k * C 0 ≤ C k := by
  exact FlowBisection.histories C A B hB h k hs

theorem projection (good bad tied : ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (hp : 0 ≤ good) (ht : 0 ≤ tied) (hb : tied ≤ bad)
    (hs : bad ≤ ε*(good+bad)) : tied ≤ ε*(good+tied) := by
  exact FlowBisection.projection good bad tied ε he hp ht hb hs

theorem smallBoundary (d l h t e : ℝ) (hd : 20 ≤ d)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hs : 0 < l+h)
    (he : 2*e ≤ d*l/20+2*l) (ht : t ≤ d*l/3+(d-1)*h/2) :
    (d+1)*t < d*(d*(l+h)-t-2*e) := by
  exact FlowBisection.smallBoundary d l h t e hd hl hh hs he ht

theorem improving (s : Finset ℕ) (a t u : ℕ → ℝ) (d : ℝ)
    (hd : 20 ≤ d) (hne : s.Nonempty)
    (ha : ∑ i ∈ s, a i ≤ (s.card : ℝ)*d/20)
    (ht : ∀ i ∈ s, t i ≤ d/3) (hu : ∀ i ∈ s, u i ≤ 1) :
    ∃ i ∈ s, a i + t i + u i < d/2 := by
  exact FlowBisection.improving s a t u d hd hne ha ht hu

theorem certificate (n d b x t c : ℝ) (hn : 0 < n) (hd : 0 < d)
    (hx : 0 < x) (hb : 256*(d+1)*b < n*d)
    (hgap : d*x ≤ 256*c) (hflow : loss n d b x t ≤ n*d*c) :
    t < c := by
  exact FlowBisection.certificate n d b x t c hn hd hx hb hgap hflow

theorem exchange (cut b t u c e : ℝ)
    (hc : t < c) (he : u < e) (hcut : b+c+e ≤ cut+t+u) : b < cut := by
  exact FlowBisection.exchange cut b t u c e hc he hcut

end FlowBisectionChallenge
