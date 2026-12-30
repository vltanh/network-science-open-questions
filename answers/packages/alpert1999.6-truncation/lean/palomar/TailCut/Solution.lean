module

public import TailCut.Amplification

public section
open Finset
open TailCut
open scoped Classical

namespace TailCutChallenge

theorem traceIdentity {V K I : Type} [Fintype V] [Fintype K] [Fintype I]
    (U : V → I → ℝ) (P : V → K) (l : I → ℝ) :
    energy l (mass U P) = traceCost (spectral U l) P := by
  exact TailCut.traceIdentity U P l

theorem scoreIdentity {V K I : Type} [Fintype V] [Fintype K] [Fintype I]
    (U : V → I → ℝ) (P : V → K) (l : I → ℝ) (s : Finset I) (H : ℝ)
    (ho : ∀ v w, spectral U (fun _ => 1) v w = if v = w then 1 else 0) :
    energy (filled s l H) (mass U P) + score s l (mass U P) H =
      H * Fintype.card V := by
  exact TailCut.scoreIdentity U P l s H ho

theorem bracket {I : Type} [Fintype I] (l z : I → ℝ) (s t : Finset I)
    (hst : s ⊆ t) (hz : ∀ i, 0 ≤ z i) (a b H : ℝ) (hab : a ≤ b)
    (hs : ∀ i ∉ s, a ≤ l i ∧ l i ≤ H) (ht : ∀ i ∉ t, b ≤ l i) :
    energy (filled s l a) z ≤ energy (filled t l b) z ∧
    energy (filled t l b) z ≤ energy l z ∧
    energy l z ≤ energy (filled t l H) z ∧
    energy (filled t l H) z ≤ energy (filled s l H) z := by
  exact TailCut.bracket l z s t hst hz a b H hab hs ht

theorem approximation {I : Type} [Fintype I] (l x y : I → ℝ) (s : Finset I)
    (a b H : ℝ) (ha : 0 < a) (hh : 0 < H) (hab : a ≤ b)
    (hl : ∀ i, 0 ≤ l i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i ∉ s, a ≤ l i ∧ l i ≤ b)
    (opt : energy (filled s l H) x ≤ energy (filled s l H) y) :
    min a H * energy l x ≤ max b H * energy l y := by
  exact TailCut.approximation l x y s a b H ha hh hab hl hx hy hs opt

theorem support {I : Type} [Fintype I] (z : I → ℝ) (a b : ℝ) (hab : a ≤ b) :
    IsGreatest {y : ℝ | ∃ u : I → ℝ, (∀ i, a ≤ u i ∧ u i ≤ b) ∧
      y = ∑ i, (u i-a)*z i} ((b-a)*∑ i, max (z i) 0) := by
  exact TailCut.support z a b hab

theorem leafEquality {I : Type} [Fintype I] (x : ℝ) (y w : I → ℝ) (m h : ℝ)
    (hx : 0 ≤ x) (hy : ∀ i, 0 ≤ y i) (hh : 0 < h) (hw : ∀ i, w i < h)
    (budget : x + ∑ i, y i ≤ m)
    (best : h*m ≤ h*x + ∑ i, w i*y i) : x = m := by
  exact TailCut.leafEquality x y w m h hx hy hh hw budget best

theorem pathError {I : Type} [Fintype I] (R : I → I → ℝ) (w e : I → ℝ)
    (l : ℝ) (hl : 4 < l) (he : ∑ i, |e i| = 1)
    (hr : ∀ j, ∑ i, |R i j| ≤ 4)
    (hw : ∀ i, l*w i = (∑ j, R i j*w j) - e i) :
    ∑ i, |w i + e i/l| ≤ 4/(l*(l-4)) := by
  exact TailCut.pathError R w e l hl he hr hw

theorem parameters (q l H N : ℝ) (hq : 100000 ≤ q)
    (hl : q+7/4 ≤ l) (hu : l ≤ q+6)
    (hH : 400*q^3+1 ≤ H) (hb : H ≤ 1200*q^3)
    (hn : 1 ≤ N) (hN : N ≤ 4) :
    1/(2*q) ≤ 1/(l-1) ∧ 1/(l-1) ≤ 1/(q+3/4) ∧
    80*q^3 ≤ (H-l)/N ∧ (H-l)/N ≤ 1200*q^3 := by
  exact TailCut.parameters q l H N hq hl hu hH hb hn hN

theorem barrier (q : ℕ) (hq : 100000 ≤ q) (s : Profile) (hs : feasible q s)
    (B G e : ℝ) (hb : 1/(2*q:ℝ) ≤ B) (hu : B ≤ 1/((q:ℝ)+3/4))
    (hg : 80*(q:ℝ)^3 ≤ G) (he : |e| ≤ 8/(q:ℝ)^2) (hc : cut q s ≤ q+1) :
    5*(q:ℝ) ≤ treeScore q s B G e := by
  exact TailCut.barrier q hq s hs B G e hb hu hg he hc

theorem treeOptimum (q : ℕ) (hq : 100000 ≤ q) (s : Profile) (hs : feasible q s)
    (B G e z : ℝ) (hb : 1/(2*q:ℝ) ≤ B) (hu : B ≤ 1/((q:ℝ)+3/4))
    (hg : 80*(q:ℝ)^3 ≤ G) (hG : G ≤ 1200*(q:ℝ)^3)
    (he : cut q s ≤ q+2 → |e| ≤ 8/(q:ℝ)^2) (hz : |z| ≤ 8/(q:ℝ)^2)
    (opt : treeScore q s B G e ≤ treeScore q (trial q) B G z) :
    cut q s = q+2 := by
  exact TailCut.treeOptimum q hq s hs B G e z hb hu hg hG he hz opt

theorem expansion (q p m C B G e δ : ℝ) (hq : 100000 ≤ q) (hp : p = (10*q)^4)
    (hδ : 0 < δ) (hm : 0 ≤ m) (hC : m ≤ C) (hex : C ≥ δ*q*m*(1-m/p))
    (hb : 1/(2*q) ≤ B) (hu : B ≤ 1/(q+3/4)) (hg : p/5 ≤ G)
    (h : Bool) (j : ℝ) (hj : j ≤ q)
    (bal : h = false → q+1 ≤ m+j)
    (he : m < q/2 → |e| ≤ 8/q^2)
    (opt : C + G*((if h then 1 else 0) - j*B + e)^2 ≤ q^2) :
    min 1 (δ/4) * q^2 ≤ C := by
  exact TailCut.expansion q p m C B G e δ hq hp hδ hm hC hex hb hu hg h j hj bal he opt

end TailCutChallenge
