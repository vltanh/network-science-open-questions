module

public import CubeWalk.Main

public section
open Finset
open scoped Classical
open CubeWalk

namespace CubeWalkChallenge

theorem axisTable (face : Bool) (z : Axis) (hz : z ≠ 0) :
    row face z = if face then (if first face z then (1, 2, 3) else (0, 2, 4))
      else (if first face z then (1, 4, 4) else (0, 6, 3)) := by
  exact CubeWalk.axisTable face z hz

theorem descent {W G : Type} (f : W → G) (r : W → ℕ) (A B E : Finset W)
    (h : ∀ x ∈ A, x ∉ B → ∃ y ∈ A, f y = f x ∧ r y < r x)
    (he : ∀ x ∈ E, ∃ y ∈ A, f y = f x) :
    E.image f ⊆ B.image f := by
  exact CubeWalk.descent f r A B E h he

theorem imageTest {W G Ω : Type} [Fintype Ω] [Fintype G] (f : W → G)
    (x : Ω → W) (r : W → ℕ) (A B : Finset W) (E : Finset Ω)
    (h : ∀ u ∈ A, u ∉ B → ∃ v ∈ A, f v = f u ∧ r v < r u)
    (he : ∀ i ∈ E, ∃ v ∈ A, f v = f (x i)) :
    ∃ D : Finset G, (#E : ℝ) / Fintype.card Ω - (#B : ℝ) / Fintype.card G ≤
      (#(univ.filter fun i => f (x i) ∈ D) : ℝ) / Fintype.card Ω - (#D : ℝ) / Fintype.card G := by
  exact CubeWalk.imageTest f x r A B E h he

theorem cutoffs :
    threshold < 23 / 125 ∧
    (23 : ℝ) / 125 <
      (191066489698833079890104917534707 + 13299010058274443225256385563954) / 27^23 -
        1611804761036441301 / 43252003274489856000 ∧
    (23 : ℝ) / 125 <
      (5404214939153379157497247432704 + 36826717524924841716448018432) / 18^25 -
        1802463294373129352 / 43252003274489856000 := by
  exact CubeWalk.cutoffs

theorem step {ι : Type} [Fintype ι] (D : (ι → ℝ) → ι → ℝ) (h : IsProjection D)
    (f u : ι → ℝ) :
    ip (average D u) (average D u) ≤ ip u u ∧
      (ip f u - ip f (average D u)) ^ 2 ≤
        (3 / 2 * cost D f) * (ip u u - ip (average D u) (average D u)) := by
  exact CubeWalk.step D h f u

theorem trajectory {ι : Type} [Fintype ι] (D : ℕ → (ι → ℝ) → ι → ℝ)
    (z : ℕ → ι → ℝ) (f : ι → ℝ) (n : ℕ) (B : ℝ) (hf : ip f f = 1)
    (hz : z 0 = f) (hd : ∀ i < n, IsProjection (D i))
    (hs : ∀ i < n, z (i+1) = average (D i) (z i))
    (hb : ∑ i ∈ range n, cost (D i) f ≤ B) :
    1 - ip f (z n) ≤ loss B := by
  exact CubeWalk.trajectory D z f n B hf hz hd hs hb

theorem sphere {G W : Type} [Fintype W] (k : G → ℝ) (p : W → G)
    (S : Finset G) (H : ℝ) (hk : ∀ g, k g ≤ 1) (hp : S ⊆ univ.image p)
    (h : ∑ w, (1 - k (p w)) ≤ Fintype.card W * H) :
    volume (#S) (Fintype.card W) H ≤ ∑ g ∈ S, k g ^ 2 := by
  exact CubeWalk.sphere k p S H hk hp h

theorem profile {G I : Type} [Fintype G] [Fintype I] (k : G → ℝ)
    (S : I → Finset G) (W : I → Type) [∀ i, Fintype (W i)] (p : ∀ i, W i → G)
    (H : I → ℝ) (m : ℝ) (hm : 0 ≤ m) (hk : ∀ g, k g ≤ 1)
    (ht : m * ∑ g, k g ^ 2 = Fintype.card G)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hp : ∀ i, S i ⊆ univ.image (p i))
    (h : ∀ i, ∑ w, (1 - k (p i w)) ≤ Fintype.card (W i) * H i) :
    m * ∑ i, volume (#(S i)) (Fintype.card (W i)) (H i) ≤ Fintype.card G := by
  exact CubeWalk.profile k S W p H m hm hk ht hd hp h

theorem orbit {ι : Type} (A : Finset ι) (mass : ι → ℕ) (h d m : ℕ)
    (ha : #A * h = 12) (hd : ∀ i ∈ A, d ≤ mass i)
    (hm : ∑ i ∈ A, mass i ≤ 12 * m) : d ≤ h * m := by
  exact CubeWalk.orbit A mass h d m ha hd hm

theorem rounding (u : ℝ) (hu : u ≤ (1 + 5000 / 2^30 : ℝ)^100 - 1) :
    u ≤ 1 / 1000 := by
  exact CubeWalk.rounding u hu

theorem rows {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (u : ι → ℝ) (a : ℝ)
    (hs : ∀ i j, K i j = K j i) (hb : ∀ i, ∑ j, |K i j| ≤ a) :
    -a * ip u u ≤ form K u := by
  exact CubeWalk.rows K u a hs hb

theorem enclosure {ι : Type} [Fintype ι] (F A G : ι → ι → ℝ) (u : ι → ℝ)
    (hg : 0 ≤ form G u)
    (hs : ∀ i j, defect A G i j = defect A G j i)
    (hb : ∀ i, ∑ j, |defect A G i j| ≤ 1 / 96)
    (he : form F u - form A u ≤ 1 / 1000 * ip u u) :
    form F u ≤ 197 / 200 * ip u u := by
  exact CubeWalk.enclosure F A G u hg hs hb he

theorem powers (x : ℝ) (h : 0 ≤ x) (hu : x ≤ 2 / 3) :
    (1 - 3 / 2 * x) ^ 668 ≤ (1 - x) ^ 1000 := by
  exact CubeWalk.powers x h hu

theorem grid {ι : Type} [Fintype ι] (z : ι → ℝ) (t m : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, z i ≤ t 0) (hd : ∀ j < n, t (j+1) ≤ t j)
    (hm : ∀ j < n, (#(univ.filter fun i => t (j+1) < z i) : ℝ) ≤ m j) :
    ∑ i, z i ≤ Fintype.card ι * t n + ∑ j ∈ range n, m j * (t j - t (j+1)) := by
  exact CubeWalk.grid z t m n h hd hm

theorem thresholdTest {ι : Type} [Fintype ι] (p : ι → ℝ)
    (h : (Fintype.card ι : ℝ) * ∑ i, (p i - 1 / Fintype.card ι) ^ 2 ≤ 133 / 1000) :
    (∑ i, |p i - 1 / Fintype.card ι|) / 2 < threshold := by
  exact CubeWalk.thresholdTest p h

end CubeWalkChallenge
