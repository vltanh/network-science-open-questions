module

public import SelectiveTrace.Main

public section
open Finset
open scoped Classical
open SelectiveTrace

namespace SelectiveTraceChallenge

theorem coverage {X : Type} [Fintype X] (P T : X → Prop)
    (h : ∀ x, T x → P x) :
    mass P = mass T + mass (fun x => P x ∧ ¬ T x) := by
  exact SelectiveTrace.coverage P T h

theorem orderedPower {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]
    (w : J → ℝ) (A : J → Matrix V V ℝ) (m : ℕ) :
    mix w A ^ m = ∑ h : Fin m → J, (∏ j, w (h j)) • blocks A h := by
  exact SelectiveTrace.orderedPower w A m

theorem joins {V J X : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype X]
    (w : J → ℝ) (A : J → Matrix V V ℝ) (m : ℕ)
    (P T : (Fin m → J) → X → Prop)
    (hp : ∀ h, (blocks A h).trace = mass (P h))
    (ht : ∀ h x, T h x → P h x) :
    (mix w A ^ m).trace = shifted w (fun h => mass (T h)) +
      shifted w (fun h => mass (fun x => P h x ∧ ¬ T h x)) := by
  exact SelectiveTrace.joins w A m P T hp ht

theorem spectralMoment {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (h : A.IsHermitian) (m : ℕ) (he : Even m) :
    (A^m).trace = ∑ j, |h.eigenvalues j|^m := by
  exact SelectiveTrace.spectralMoment A h m he

theorem detection {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    (A : Ω → Matrix V V ℝ) (h : ∀ ω, (A ω).IsHermitian) (m : ℕ) (he : Even m)
    (B : Ω → Prop) (v : Ω → ℝ) (hv : ∀ ω, 0 ≤ v ω) (u : ℝ) (hu : 0 < u)
    (hb : ∀ ω, B ω → ∃ j, 2*u ≤ |(h ω).eigenvalues j| + v ω) :
    mass B ≤ (∑ ω, (A ω ^ m).trace)/u^m + (∑ ω, v ω)/u := by
  exact SelectiveTrace.detection A h m he B v hv u hu hb

theorem comparison {V J X Ω : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [Fintype X] [Fintype Ω]
    (w : J → ℝ) (A : Ω → J → Matrix V V ℝ) (m : ℕ) (he : Even m)
    (h : ∀ ω, (mix w (A ω)).IsHermitian)
    (P T : Ω → (Fin m → J) → X → Prop)
    (hp : ∀ ω g, (blocks (A ω) g).trace = mass (P ω g))
    (ht : ∀ ω g x, T ω g x → P ω g x)
    (B : Ω → Prop) (v : Ω → ℝ) (hv : ∀ ω, 0 ≤ v ω) (u : ℝ) (hu : 0 < u)
    (hb : ∀ ω, B ω → ∃ j, 2*u ≤ |(h ω).eigenvalues j| + v ω)
    (C D E : ℝ)
    (hc : shifted w (fun g => ∑ ω, mass (T ω g)) ≤ C)
    (hd : shifted w (fun g => ∑ ω, mass (fun x => P ω g x ∧ ¬ T ω g x)) ≤ D)
    (hz : (∑ ω, v ω) ≤ E) :
    mass B ≤ (C+D)/u^m + E/u := by
  exact SelectiveTrace.comparison w A m he h P T hp ht B v hv u hu hb C D E hc hd hz

theorem template (v e b m r : ℤ) (hm : 1 ≤ m) (hb : b ≤ m)
    (hr : e-v = r) (hd : 3*(v-b)+b ≤ 2*e) :
    v ≤ 2*r+2*m ∧ e ≤ 3*r+2*m := by
  exact SelectiveTrace.template v e b m r hm hb hr hd

theorem branching (v e D r : ℤ) (hr : e-v = r)
    (hd : D + 2*(v-1) ≤ 2*e) : D-1 ≤ 2*r+1 := by
  exact SelectiveTrace.branching v e D r hr hd

theorem windows (F : ℕ → ℝ) (a C : ℝ) (s : ℕ) (hs : 0 < s) (ha : 0 ≤ a)
    (hi : ∀ k < s, F k ≤ C*a^k)
    (ht : ∀ k, F (s+k) ≤ a^s * F k) :
    ∀ k, F k ≤ C*a^k := by
  exact SelectiveTrace.windows F a C s hs ha hi ht

theorem geometricTail (q u : ℝ) (a p : ℕ) (hq : 0 < q) (hu : 0 < u) (ht : q*u^a < 1) :
    Summable (fun n : ℕ => (n+1:ℝ)^p * q^n * u^(a*n)) := by
  exact SelectiveTrace.geometricTail q u a p hq hu ht

theorem initial (a b : ℝ) (h : a ≠ b) :
    wave a b 0 = a+b ∧ wave a b 1 = (a+b)^2-(a*b+1) := by
  exact SelectiveTrace.initial a b h

theorem recurrence (a b : ℝ) (k : ℕ) :
    wave a b (k+2) = (a+b)*wave a b (k+1) - a*b*wave a b k := by
  exact SelectiveTrace.recurrence a b k

theorem shiftPower (q a : ℝ) (p k : ℕ) :
    (∑ i : Fin (p+1), weight q p i * a^(k+i.val)) = a^k*(a-q)^p := by
  exact SelectiveTrace.shiftPower q a p k

theorem shiftWave (q a b : ℝ) (p k : ℕ) :
    (∑ i : Fin (p+1), weight q p i * wave a b (k+i.val)) =
      ((a^2-1)*a^k*(a-q)^p - (b^2-1)*b^k*(b-q)^p)/(a-b) := by
  exact SelectiveTrace.shiftWave q a b p k

theorem separation (u v a b L D : ℝ) (k : ℕ)
    (hu : 0 < L) (hv : 0 ≤ D) (ha : L ≤ |u|) (hb : |v| ≤ D)
    (ht : 2*D*|b|^k ≤ L*|a|^k) :
    L*|a|^k/2 ≤ |u*a^k-v*b^k| := by
  exact SelectiveTrace.separation u v a b L D k hu hv ha hb ht

end SelectiveTraceChallenge
