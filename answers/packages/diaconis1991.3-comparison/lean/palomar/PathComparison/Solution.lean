module

public import PathComparison.Main

public section
open Finset
open scoped Classical
open PathComparison

namespace PathComparisonChallenge

theorem loads {P I F : Type} [Fintype P] [Fintype F]
    (p : P → ℝ) (H : P → I → Prop) (path : P → Finset F) (r : F → ℝ) (i : I) :
    row (shared p H path) r i =
      ∑ q, if H q i then p q * ∑ f ∈ path q, r f else 0 := by
  exact PathComparison.loads p H path r i

theorem comparison {I F : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (C : I → F → ℝ) (D r : F → ℝ) (hD : ∀ f, 0 < D f) (hr : ∀ f, 0 < r f) :
    let K := peak (fun f => D f * r f)
    let z := fun f => D f * r f / K
    profile z ∧ peak (row C r) / K = ratio (scaled C D) z ∧
      (peak (row C r) < K ↔ ∀ i, excess (scaled C D) i < slack (scaled C D) z i) ∧
      (K < peak (row C r) ↔ ∃ i, slack (scaled C D) z i < excess (scaled C D) i) := by
  exact PathComparison.comparison C D r hD hr

theorem realize {F : Type} [Fintype F] [Nonempty F] (D z : F → ℝ) (b : ℝ)
    (hD : ∀ f, 0 < D f) (hz : profile z) (hb : 0 < b) :
    ∃ Q : F → ℝ, (∀ f, 0 < Q f ∧ Q f ≤ b) ∧
      ∀ f, D f * (Q f)⁻¹ / peak (fun g => D g * (Q g)⁻¹) = z f := by
  exact PathComparison.realize D z b hD hz hb

theorem upperBound {I F : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (A : I → F → ℝ) (ha : ∀ i f, 0 ≤ A i f) :
    IsGreatest {s : ℝ | ∃ z, profile z ∧ ratio A z = s} (peak (fun i => ∑ f, A i f)) := by
  exact PathComparison.upperBound A ha

theorem lowerBound {I F : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (A : I → F → ℝ) (ha : ∀ i f, 0 ≤ A i f) (m : ℝ) (hm : IsLeast (Set.range (column A)) m) :
    IsGLB {s : ℝ | ∃ z, profile z ∧ ratio A z = s} m ∧
      ((∃ z, profile z ∧ ratio A z = m) ↔
        ∃ f, column A f = m ∧ ∀ i, A i f = m → ∀ g, g ≠ f → A i g = 0) := by
  exact PathComparison.lowerBound A ha m hm

theorem strictColumn {I : Type} [Fintype I] [Nonempty I] (c : I → ℝ)
    (a b : I) (D u v p : ℝ) (hp : 0 < p) (hu : 2*p ≤ u) (hD : D = max u v)
    (ha : c a + p ≤ u) (hb : c b < v ∨ v < u ∧ c b ≤ v)
    (ho : ∀ i, i ≠ a → i ≠ b → 2*c i ≤ u+v ∧ (2*c i = u+v → min u v = 0)) :
    peak (fun i => c i / D) < 1 := by
  exact PathComparison.strictColumn c a b D u v p hp hu hD ha hb ho

theorem pairedMin {F : Type} [Fintype F] [Nonempty F] (C : F → F → ℝ)
    (D : F → ℝ) (hD : ∀ f, 0 < D f) (hc : ∀ i f, C i f ≤ C f f) :
    ∀ f, column (scaled C D) f = C f f / D f := by
  exact PathComparison.pairedMin C D hD hc

theorem regular {F : Type} [Fintype F] [Nonempty F] (C : F → F → ℝ) (D : F → ℝ)
    (hp : ∀ f, 0 < D f) (hd : ∀ i, ∑ f, C i f = D i)
    (hc : ∀ i f, C i f = C f i) (hn : ∀ i f, 0 ≤ C i f) :
    (∀ z, profile z → ratio (scaled C D) z ≤ 1) ↔
      ∀ i f, 0 < C i f → D i = D f := by
  exact PathComparison.regular C D hp hd hc hn

theorem sparseRow {F : Type} [Fintype F] (a : F → ℝ) (e : F) (s : Finset F)
    (ha : a e ≤ 1) (hs : e ∉ s) (hb : ∀ f ∈ s, a f ≤ 1/2)
    (hz : ∀ f, f ≠ e → f ∉ s → a f = 0) :
    ∑ f, a f ≤ 1 + (s.card:ℝ)/2 := by
  exact PathComparison.sparseRow a e s ha hs hb hz

theorem denseRow {F : Type} [Fintype F] (a : F → ℝ) (s : Finset F) (c : ℝ)
    (hs : ∀ f ∈ s, a f ≤ 1) (hb : ∀ f ∈ sᶜ, a f ≤ c/4) :
    ∑ f, a f ≤ s.card + ((Fintype.card F:ℝ) - s.card) * (c/4) := by
  exact PathComparison.denseRow a s c hs hb

end PathComparisonChallenge
