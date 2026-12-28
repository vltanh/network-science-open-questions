module

public import DirectTraces.Main

public section
open Finset Filter Topology
open scoped Classical
open DirectTraces

namespace DirectTracesChallenge

theorem idealWeight (d i : ℕ) (hi : i ∈ nodes d) :
    weight d (ideal d) i =
      2 * ∏ j ∈ nodes i, ((d:ℝ)-i+j) / (d+j:ℝ) := by
  exact DirectTraces.idealWeight d i hi

theorem attenuation (d i : ℕ) (hi : i ∈ nodes d) :
    weight d (ideal d) i ≤ 2 * Real.exp (-((i:ℝ)^2)/(2*d)) := by
  exact DirectTraces.attenuation d i hi

theorem spacing (d b : ℕ) (hb : b ≤ 1) :
    (∀ i ∈ nodes d, 32*d ≤ sample d b i ∧ sample d b i % 2 = b ∧
      ideal d i ≤ sample d b i ∧ (sample d b i:ℝ) ≤ ideal d i + 8*d) ∧
    ∀ i ∈ nodes d, ∀ j ∈ nodes d, i < j →
      0 < ideal d i - ideal d j ∧
      ideal d i - ideal d j ≤ (sample d b i:ℝ) - sample d b j := by
  exact DirectTraces.spacing d b hb

theorem rounded (d b i : ℕ) (hb : b ≤ 1) (hi : i ∈ nodes d) :
    weight d (fun j => (sample d b j:ℝ)) i ≤ 2 := by
  exact DirectTraces.rounded d b i hb hi

theorem total (d b : ℕ) (hb : b ≤ 1) :
    (∑ i ∈ nodes d, (sample d b i:ℝ)) ≤ 72*(d:ℝ)^3 := by
  exact DirectTraces.total d b hb

theorem grid (d b : ℕ) (hb : b ≤ 1) :
    Grid d (fun i => (sample d b i:ℝ)) := by
  exact DirectTraces.grid d b hb

theorem basisBound (d : ℕ) (n : ℕ → ℝ) (z : ℂ) (hg : Grid d n)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) :
    (∑ i ∈ insert 0 (nodes d),
      ‖(Lagrange.basis (insert 0 (nodes d)) (point n) i).eval z‖) ≤ 3 * Real.exp 1 := by
  exact DirectTraces.basisBound d n z hg hz

theorem cubic (d b : ℕ) (P : Polynomial ℂ) (M : ℝ) (z : ℂ)
    (hb : b ≤ 1) (hp : P.natDegree ≤ d) (h₀ : ‖P.eval 0‖ ≤ M)
    (hs : ∀ m : ℕ, 32*d ≤ m → m % 2 = b → ‖P.eval ((m:ℂ)⁻¹)‖ ≤ M)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) : ‖P.eval z‖ ≤ 3 * Real.exp 1 * M := by
  exact DirectTraces.cubic d b P M z hb hp h₀ hs hz

theorem rational (d b : ℕ) (P : Polynomial ℂ) (M : ℝ) (z : ℂ)
    (I : Finset ℕ) (a : ℕ → ℂ) (hb : b ≤ 1) (hp : P.natDegree ≤ d)
    (h₀ : ‖P.eval 0‖ ≤ M)
    (hs : ∀ m : ℕ, 32*d ≤ m → m % 2 = b → ‖P.eval ((m:ℂ)⁻¹)‖ ≤ M)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) (ht : ∑ j ∈ I, ‖a j * z‖ ≤ 1/2) :
    1/2 ≤ ‖∏ j ∈ I, (1 - a j * z)‖ ∧
    ‖P.eval z / ∏ j ∈ I, (1 - a j * z)‖ ≤ 6 * Real.exp 1 * M := by
  exact DirectTraces.rational d b P M z I a hb hp h₀ hs hz ht

theorem series (d b : ℕ) (P : Polynomial ℂ) (M : ℝ)
    (I : Finset ℕ) (a : ℕ → ℂ) (hd : 0 < d) (hb : b ≤ 1) (hp : P.natDegree ≤ d)
    (h₀ : ‖P.eval 0‖ ≤ M)
    (hs : ∀ m : ℕ, 32*d ≤ m → m % 2 = b → ‖P.eval ((m:ℂ)⁻¹)‖ ≤ M)
    (ha : ∑ j ∈ I, ‖a j‖ ≤ 36*(d:ℝ)^3) :
    ∃ c : ℕ → ℂ, (∀ j, ‖c j‖ ≤ 6 * Real.exp 1 * M * (72*(d:ℝ)^3)^j) ∧
      ∀ (r : ℕ) (z : ℂ), ‖z‖ * (72*(d:ℝ)^3) ≤ 1/2 →
      ‖P.eval z / (∏ j ∈ I, (1 - a j * z)) - ∑ j ∈ range r, c j * z^j‖ ≤
        12 * Real.exp 1 * M * (‖z‖ * (72*(d:ℝ)^3))^r := by
  exact DirectTraces.series d b P M I a hd hb hp h₀ hs ha

theorem geometric (A M : ℝ) (r : ℕ) (f : ℕ → ℝ) (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hf : ∀ j : ℕ, |f j| ≤ A * (M*2^j)^(3*r) * (1/2:ℝ)^(j*(3*r+1))) :
    Summable f ∧ |∑' j, f j| ≤ 2*A*M^(3*r) := by
  exact DirectTraces.geometric A M r f ha hm hf

theorem cycle (v e f : ℕ) (hd : 2*v ≤ 2*e+f) (hs : e+f ≤ v) :
    e = v ∧ f = 0 := by
  exact DirectTraces.cycle v e f hd hs

theorem paired {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (a b : ι → ℝ) (c d w : κ → ℝ) (M : ℝ)
    (hw : ∀ j ∈ J, |w j| ≤ M) :
    (∑ i ∈ I, ∑ j ∈ J, a i * b i * (c j * (d j * w j)))^2 ≤
      ((∑ i ∈ I, a i^2) * ∑ i ∈ I, b i^2) *
      ((∑ j ∈ J, c j^2) * (∑ j ∈ J, d j^2) * M^2) := by
  exact DirectTraces.paired I J a b c d w M hw

theorem detection {ι : Type} (I E : Finset ι) (p a b : ι → ℝ)
    (n k D : ℕ) (C : ℝ) (hn : 0 < n) (hd : 0 < D) (hs : E ⊆ I)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hpos : ∀ i ∈ I, a i ≤ b i)
    (he : ∀ i ∈ E, 1 ≤ (D:ℝ) * n * (b i - a i))
    (hm : Matched n k C (∑ i ∈ I, p i * a i) (∑ i ∈ I, p i * b i)) :
    ∑ i ∈ E, p i ≤ 2 * C * D * (k:ℝ)^6 / n := by
  exact DirectTraces.detection I E p a b n k D C hn hd hs hp hpos he hm

theorem probability (C : ℝ) (p : ℕ → ℝ) (h₀ : ∀ n, 0 ≤ p n)
    (hp : ∀ n : ℕ, 0 < n → p n ≤ C / n) :
    Tendsto p atTop (𝓝 0) := by
  exact DirectTraces.probability C p h₀ hp

end DirectTracesChallenge
