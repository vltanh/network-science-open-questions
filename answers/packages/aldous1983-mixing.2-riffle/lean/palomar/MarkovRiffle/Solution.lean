module

public import MarkovRiffle.Main

public section
open Finset
open scoped Classical
open MarkovRiffle

namespace MarkovRiffleChallenge

theorem gate (p u v : ℝ) :
    (p * u + (1 - p) * v) ^ 2 + (p * v + (1 - p) * u) ^ 2 =
      u ^ 2 + v ^ 2 - 2 * p * (1 - p) * (u - v) ^ 2 := by
  exact MarkovRiffle.gate p u v

theorem covariance {Ω ι : Type} [Fintype Ω] [Fintype ι] (P : Law Ω)
    (Z : Ω → ι → ℝ) (x : ι → ℝ) (K : ℝ)
    (h : ∀ i, ∑ j, |P.avg (fun ω => Z ω i * Z ω j)| ≤ K) :
    P.avg (fun ω => (∑ i, x i * Z ω i) ^ 2) ≤ K * ∑ i, x i ^ 2 := by
  exact MarkovRiffle.covariance P Z x K h

theorem pairing {Ω ι J : Type} [Fintype Ω] [Fintype ι] [Fintype J] (P : Law Ω)
    (Z : Ω → ι → ℝ) (D : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ D i j)
    (h : ∀ f : J × Bool → ι, ∃ σ : Equiv.Perm (J × Bool),
      P.avg (fun ω => ∏ t, Z ω (f t)) ≤
        ∏ j, D (f (σ (j, false))) (f (σ (j, true)))) :
    P.avg (fun ω => (∑ i, Z ω i) ^ (2 * Fintype.card J)) ≤
      ((2 * Fintype.card J).factorial : ℝ) * (∑ i, ∑ j, D i j) ^ Fintype.card J := by
  exact MarkovRiffle.pairing P Z D hd h

theorem selected (b : ℕ → Bool) (i j k : ℕ) (hne : i ≠ j)
    (ha : i < j ↔ b i = b j) :
    arc (before b) i j k ↔ arc (· < ·) i j k ∧ (i ≤ k ↔ b k = b i) := by
  exact MarkovRiffle.selected b i j k hne ha

theorem orientation {Ω : Type} [Fintype Ω] (P : Law Ω) (Y : Selection Ω)
    (m r s B K : ℝ) (hr : 1 ≤ r) (hm : r + 1 ≤ m) (h : Bounds P Y r s B K) :
    Y.cost P m ≤ (13 / 50) * (6 * weight r + weight (m - r)) * s ^ 2 * Y.prob P +
      err r B K := by
  exact MarkovRiffle.orientation P Y m r s B K hr hm h

theorem arcPair {Ω : Type} [Fintype Ω] (P : Law Ω) (Y Z : Selection Ω)
    (m r s B D K a : ℝ) (hr : 1 ≤ r) (hm : r + 1 ≤ m)
    (hy : Bounds P Y r s B K) (hz : Bounds P Z (m - r) (-s) D K)
    (py : Y.prob P ≤ (1 + a) / 2) (pz : Z.prob P ≤ (1 + a) / 2) :
    Y.cost P m + Z.cost P m ≤
      (91 / 100) * (1 + a) * (weight r + weight (m - r)) * s ^ 2 +
      err r B K + err (m - r) D K := by
  exact MarkovRiffle.arcPair P Y Z m r s B D K a hr hm hy hz py pz

theorem density (r R N M U v : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (ht : R ≤ 2 * r)
    (hv : 0 ≤ v) (hu : 0 ≤ U) (hold : R - 16 * N ≤ v * scale R)
    (hsize : r ≤ R / 2 + 3 * U * scale r ∨ r ≤ 8 * N)
    (hcount : N / 2 - U * scale r ≤ M) :
    (r - 16 * M) / scale r ≤ 7 / 8 * v + 19 * U := by
  exact MarkovRiffle.density r R N M U v hr hR ht hv hu hold hsize hcount

theorem windows {ι : Type} (f : ι → ℝ) (x G : ℝ) (L : ℕ) (hL : 0 < L)
    (A : Fin L → Finset ι) (hsize : ∀ i, L ≤ #(A i) ∧ #(A i) ≤ 2 * L)
    (hcost : ∀ i, ∑ j ∈ A i, (x - f j) ^ 2 ≤ G) :
    Real.sqrt L * (x ^ 2 - 2 * G) ≤
      4 * ∑ i, weight #(A i) * (∑ j ∈ A i, f j) ^ 2 := by
  exact MarkovRiffle.windows f x G L hL A hsize hcost

theorem drift (A C E W E' W' g : ℝ) (ha : 1 ≤ A) (hc : 1 ≤ C)
    (he : 0 ≤ E) (hw : 0 ≤ W) (hdrop : E' ≤ E - g)
    (hpot : W' ≤ 91 / 100 * W + C * E) (hcontrol : E ≤ W / (100 * C) + A * g) :
    potential E' W' (1 / (2 * A * C)) ≤
      (1 - 1 / (20 * A)) * potential E W (1 / (2 * A * C)) := by
  exact MarkovRiffle.drift A C E W E' W' g ha hc he hw hdrop hpot hcontrol

theorem decay (A C : ℝ) (ha : 1 ≤ A) (hc : 1 ≤ C) (E W g : ℕ → ℝ)
    (he : ∀ t, 0 ≤ E t) (hw : ∀ t, 0 ≤ W t)
    (hdrop : ∀ t, E (t + 1) ≤ E t - g t)
    (hpot : ∀ t, W (t + 1) ≤ 91 / 100 * W t + C * E t)
    (hcontrol : ∀ t, E t ≤ W t / (100 * C) + A * g t) (k : ℕ) :
    E k ≤ (1 - 1 / (20 * A)) ^ k * potential (E 0) (W 0) (1 / (2 * A * C)) := by
  exact MarkovRiffle.decay A C ha hc E W g he hw hdrop hpot hcontrol k

theorem tag {Ω ι : Type} [Fintype Ω] [Fintype ι] (P : Law Ω) (x : Ω → ι → ℝ) :
    (P.avg (fun ω => (∑ i, |x ω i|) / 2)) ^ 2 ≤
      (Fintype.card ι : ℝ) / 4 * P.avg (fun ω => ∑ i, (x ω i) ^ 2) := by
  exact MarkovRiffle.tag P x

theorem support {Ω ι : Type} [Fintype Ω] [Fintype ι] (P : Law Ω) (f : Ω → ι)
    (A : Finset Ω) (u : ℝ) (hu : 0 < u) (h : ∀ ω ∈ A, u ≤ P.p ω) :
    ∃ D : Finset ι, (∑ ω ∈ A, P.p ω) ≤ (∑ ω, if f ω ∈ D then P.p ω else 0) ∧
      (#D : ℝ) * u ≤ 1 := by
  exact MarkovRiffle.support P f A u hu h

end MarkovRiffleChallenge
