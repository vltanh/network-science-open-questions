module

public import TieVolume.Grids

public section
open MeasureTheory Finset
open TieVolume
open scoped Classical

namespace TieVolumeChallenge

theorem orderedVolume (k : ℕ) :
    (k.factorial : ℝ) * volume.real (chamber k) ≤ 1 := by
  exact TieVolume.orderedVolume k

theorem chartVolume (k l : ℕ) (P : Set (Coord k)) (r : ℝ) (hr : 0 ≤ r)
    (A B : Coord k →ₗ[ℝ] Coord k)
    (U : Space k l →ₗ[ℝ] Space k l) (v : Space k l) (hU : |LinearMap.det U| = 1) :
    (k.factorial : ℝ) * volume.real (chart P r A B U v) ≤
      |LinearMap.det A| * |LinearMap.det B| * volume.real P * r^l := by
  exact TieVolume.chartVolume k l P r hr A B U v hU

theorem comparison (k l : ℕ) (ι : Type) [Fintype ι] (Q : Set (Coord k))
    (P : ι → Set (Coord k)) (A B : ι → Coord k →ₗ[ℝ] Coord k)
    (U : ι → Space k l →ₗ[ℝ] Space k l) (v : ι → Space k l)
    (r D N W : ℝ) (hr : 0 < r) (hd : 0 ≤ D)
    (hp : ∀ i, IsCompact (P i)) (hu : ∀ i, |LinearMap.det (U i)| = 1)
    (hb : ∀ i, |LinearMap.det (A i)| * |LinearMap.det (B i)| ≤ D)
    (hw : ∑ i, volume.real (P i) ≤ N * W)
    (hc : (Q ×ˢ box k r ×ˢ box l r) ≤ᵐ[volume]
      ⋃ i, chart (P i) r (A i) (B i) (U i) (v i)) :
    (k.factorial : ℝ) * volume.real Q * r^k ≤ D * N * W := by
  exact TieVolume.comparison k l ι Q P A B U v r D N W hr hd hp hu hb hw hc

theorem distinctHoles (d : ℕ) (G : Fin (d+2) → Coord (d+1) → Prop)
    (hc : ∀ x, ∃ c, G c x) (hg : prefixGap G)
    (a b : Fin (d+2)) (hne : a ≠ b) (t : ℝ)
    (ha : ∀ x, x 0 = t → ¬ G a x) (hb : ∀ x, x 0 = t → ¬ G b x) : False := by
  exact TieVolume.distinctHoles d G hc hg a b hne t ha hb

theorem alignedBound (d : ℕ) (G : Fin (d+2) → Coord (d+1) → Prop)
    (hc : ∀ x, ∃ c, G c x) (hg : prefixGap G)
    (s : Fin (d+2) → ℝ) (t g : ℝ) (hp : 0 < g)
    (hs : ∀ c, s c ∈ Set.Icc t (t+1)) (hh : ∀ c, hole G 0 c (s c) g) :
    ((d : ℝ)+1) * g ≤ 1 := by
  exact TieVolume.alignedBound d G hc hg s t g hp hs hh

theorem grids (d : ℕ) (hd : 0 < d) :
    (∀ x : Coord d, ∃ c a, x ∈ tile d c a) ∧
    (∀ c a, IsCompact (tile d c a)) ∧
    (∀ c a, ∀ x ∈ tile d c a, ∀ y ∈ tile d c a, dist x y ≤ 1) ∧
    ∀ c a b, a ≠ b → ∀ x ∈ tile d c a, ∀ y ∈ tile d c b, 1 / (d : ℝ) ≤ dist x y := by
  exact TieVolume.grids d hd

end TieVolumeChallenge
