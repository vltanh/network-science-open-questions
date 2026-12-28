module

public import FiniteSpectrum.Modes

public section
open Finset
open scoped Classical
open FiniteSpectrum

namespace FiniteSpectrumChallenge

theorem spanBound {X : Type} [Fintype X] {P : Kernel X} {μ g f : X → ℝ}
    (hp : Stationary P μ) (hg : Binary g) {L : ℝ} (hf : ∀ x y, f x - f y ≤ L) :
    energy P μ g f ≤ L * energy P μ g g := by
  exact FiniteSpectrum.spanBound hp hg hf

theorem traceLower {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ} {k : ℝ}
    (hp : Stationary P μ) (hk : lower P μ k) :
    ((Fintype.card X : ℝ) - 1) * k ≤ exitSum P := by
  exact FiniteSpectrum.traceLower hp hk

theorem column {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ} {G : X → X → ℝ}
    (hp : Stationary P μ) (hG : Green P μ G) {x y : X} (hne : x ≠ y) :
    G x y < G y y := by
  exact FiniteSpectrum.column hp hG hne

theorem greenSpan {X : Type} [Fintype X] {P : Kernel X} {μ g : X → ℝ}
    {G : X → X → ℝ} (hp : Stationary P μ) (hG : Green P μ G)
    (hg : Binary g) (x y : X) :
    let f := fun a => ∑ z, g z * G a z
    f x - f y ≤ tr G ∧ (2 < Fintype.card X → f x - f y < tr G) := by
  exact FiniteSpectrum.greenSpan hp hG hg x y

theorem kemeny {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ}
    {G : X → X → ℝ} {k : ℝ} (hp : Stationary P μ) (hG : Green P μ G)
    (hk : exactCut P μ k) :
    1 ≤ k * tr G ∧ (2 < Fintype.card X → 1 < k * tr G) := by
  exact FiniteSpectrum.kemeny hp hG hk

theorem disk {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ) {k : ℝ}
    (hk : 0 < k) (hne : ∀ i, 0 < (a i)^2 + (b i)^2)
    (htr : 1 ≤ k * ∑ i, a i / ((a i)^2 + (b i)^2)) :
    ∃ i, (a i)^2 + (b i)^2 ≤ d * k * a i ∧
      (1 < k * ∑ j, a j / ((a j)^2 + (b j)^2) →
        (a i)^2 + (b i)^2 < d * k * a i) := by
  exact FiniteSpectrum.disk hd a b hk hne htr

theorem finiteTime {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ}
    {d : ℕ} {r : ℝ} (hp : Stationary P μ) (hf : forgets P d)
    (hs : ∀ g, Binary g → ∀ t < d, ∀ x y, (P^[t] g) x - (P^[t] g) y ≤ r^t)
    (g : X → ℝ) (hg : Binary g) :
    spread μ g ≤ duration d r * energy P μ g g := by
  exact FiniteSpectrum.finiteTime hp hf hs g hg

theorem clockForgets {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    (r : ℝ) (B : (Sites d l → ℝ) → ℝ) :
    forgets (step r B) d := by
  exact FiniteSpectrum.clockForgets hd hl r B

theorem ageStationary {d : ℕ} {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    Stationary (age (d := d) r) (weights r) := by
  exact FiniteSpectrum.ageStationary hr hu

theorem ageCut {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    exactCut (age (d := d) r) (weights r) (1 / duration d r) := by
  exact FiniteSpectrum.ageCut hd hr hu

theorem prescribed {d : ℕ} {k a : ℝ} (hk : 0 < k) (ha : k < a)
    (hd : a < d * k) :
    ∃ r, 0 < r ∧ r < 1 ∧ Stationary (age (d := d) r) (weights r) ∧
      forgets (age (d := d) r) d ∧ exactCut (age (d := d) r) (weights r) (k / a) := by
  exact FiniteSpectrum.prescribed hk ha hd

theorem escape {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ (d : ℕ) (a : ℝ) (P : Kernel (Sites d 1)) (μ : Sites d 1 → ℝ),
      0 < d ∧ k < a ∧ M < a ∧ Stationary P μ ∧ forgets P d ∧ exactCut P μ (k / a) := by
  exact FiniteSpectrum.escape hk M

theorem clockStationary {d l : ℕ} (hd : 0 < d) (hl : 0 < l) :
    Stationary (clock (d := d) (l := l)) uniform := by
  exact FiniteSpectrum.clockStationary hd hl

theorem clockCut {d l : ℕ} (hd : 0 < d) (hl : 0 < l) :
    let g : Sites d l → ℝ := initial
    avg uniform g = (d : ℝ) / ((d : ℝ) + l) ∧
      energy clock uniform g g = ratio l / ((d : ℝ) + l) := by
  exact FiniteSpectrum.clockCut hd hl

theorem clockExpansion {d l : ℕ} (hd : 0 < d) (h₁ : d ≤ l) (h₂ : l ≤ d+1) :
    let g : Sites d l → ℝ := initial
    Stationary (clock (d := d) (l := l)) uniform ∧
      forgets (clock (d := d) (l := l)) d ∧ Binary g ∧
      0 < avg uniform g ∧ avg uniform g ≤ 1 / 2 ∧
      energy clock uniform g g ≤ 2 / ((d : ℝ) + l) * avg uniform g := by
  exact FiniteSpectrum.clockExpansion hd h₁ h₂

theorem clockMinimum {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    {g : Sites d l → ℝ} (hg : Binary g) (hn : ∃ x y, g x ≠ g y) :
    ratio l / ((d : ℝ) + l) ≤ energy clock uniform g g := by
  exact FiniteSpectrum.clockMinimum hd hl hg hn

theorem clockExact {d l : ℕ} (hd : 0 < d) (h₁ : d ≤ l) (h₂ : l ≤ d+1) :
    exactCut (clock (d := d) (l := l)) uniform
      (((d : ℝ) + l) / ((d : ℝ) * (l+1))) := by
  exact FiniteSpectrum.clockExact hd h₁ h₂

theorem spectralPoint {X : Type} [Fintype X] [Nontrivial X]
    {P : Kernel X} {μ : X → ℝ} {d : ℕ} (hp : Stationary P μ)
    (hf : forgets P d) (a x y : ℝ) :
    mode P μ a x y ↔ x = a ∧ y = 0 := by
  exact FiniteSpectrum.spectralPoint hp hf a x y

theorem restartUnit {X : Type} [Fintype X] [Nontrivial X]
    {μ : X → ℝ} (hp : ∀ x, 0 < μ x) (hn : ∑ x, μ x = 1) :
    Stationary (restart μ) μ ∧ exactCut (restart μ) μ 1 ∧ forgets (restart μ) 1 := by
  exact FiniteSpectrum.restartUnit hp hn

theorem realize {d : ℕ} {k a : ℝ} (hd : 0 < d) (hk : 0 < k)
    (ha : k ≤ a) (hu : a = k ∨ a < d * k) :
    ∃ (P : Kernel (Sites d 1)) (μ : Sites d 1 → ℝ),
      Stationary P μ ∧ exactCut P μ (k / a) ∧
        ∀ x y, mode P μ a x y ↔ x = a ∧ y = 0 := by
  exact FiniteSpectrum.realize hd hk ha hu

end FiniteSpectrumChallenge
