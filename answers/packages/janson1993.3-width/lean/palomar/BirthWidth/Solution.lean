module

public import BirthWidth.Truncation

public section
open Finset Filter Function Real Topology Matrix
open BirthWidth
open scoped Classical

namespace BirthWidthChallenge

theorem idle {ι : Type} [Fintype ι] (x : ι → ℝ) :
    ∑ i, rate (x i) + (∑ i, ∑ j, if i = j then 0 else x i * x j) = rate (∑ i, x i) := by
  exact BirthWidth.idle x

theorem quietLimit : Tendsto quiet atTop (𝓝 q) := by
  exact BirthWidth.quietLimit

theorem blockStep {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    mass a 0 = 1 ∧ ∀ d : ι → ℕ, 0 < ∑ i, d i →
      rate ((∑ i, a i) + (∑ i, d i : ℕ) - 1) * mass a d = step a (mass a) d := by
  exact BirthWidth.blockStep a ha

theorem blockUnique {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (p : (ι → ℕ) → ℝ) (h0 : p 0 = 1)
    (hp : ∀ d : ι → ℕ, 0 < ∑ i, d i →
      rate ((∑ i, a i) + (∑ i, d i : ℕ) - 1) * p d = step a p d) :
    p = mass a := by
  exact BirthWidth.blockUnique a ha p h0 hp

theorem flow {ι : Type} [Fintype ι] [LinearOrder ι] (K : Matrix ι ι ℝ) (v w : ι → ℝ)
    (d : ℕ) (hd : 0 < d) (hK : rising K) (hw : w = v + w ᵥ* K) :
    sectionDet K v d = 1 + ∑ i, w i := by
  exact BirthWidth.flow K v w d hd hK hw

theorem sectionLimit (ι : ℕ → Type) [∀ n, Fintype (ι n)] [∀ n, LinearOrder (ι n)]
    (K : ∀ n, Matrix (ι n) (ι n) ℝ) (v w : ∀ n, ι n → ℝ) (d : ℕ) (hd : 0 < d)
    (hK : ∀ n, rising (K n)) (hw : ∀ n, w n = v n + w n ᵥ* K n)
    (P : ℝ) (hP : Tendsto (fun n => quiet n * (1 + ∑ i, w n i)) atTop (𝓝 P)) :
    Tendsto (fun n => sectionDet (K n) (v n) d) atTop (𝓝 (P/q)) := by
  exact BirthWidth.sectionLimit ι K v w d hd hK hw P hP

theorem weightedSchur {ι : Type} [Fintype ι] (K : Matrix ι ι ℝ) (ν f : ι → ℝ) (A : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hν : ∀ i, 0 ≤ ν i) (hA : 0 ≤ A)
    (hr : ∀ i, ∑ j, K i j ≤ A) (hc : ∀ j, ∑ i, ν i * K i j ≤ ν j) :
    ∑ i, ν i * (K *ᵥ f) i ^ 2 ≤ A * ∑ i, ν i * f i ^ 2 := by
  exact BirthWidth.weightedSchur K ν f A hK hν hA hr hc

theorem factorialBound (k m : ℕ) :
    factorialMass k m ≤ 3^k * (m.factorial : ℝ) := by
  exact BirthWidth.factorialBound k m

theorem scaleDelta (l n : ℕ) (hn : l ≤ n) :
    scale l n - scale l (n+1) = l * ((n-l).factorial : ℝ) / (n+1).factorial := by
  exact BirthWidth.scaleDelta l n hn

theorem scaleLimit (l : ℕ) :
    Tendsto (fun n : ℕ => scale l n * (n : ℝ)^l) atTop (𝓝 1) := by
  exact BirthWidth.scaleLimit l

theorem truncate (l : ℕ) (hl : 0 < l) (S : ℕ → ℝ) (P : ℝ) (hP : Tendsto S atTop (𝓝 P))
    (hS : ∀ n, l ≤ n → S n - S (n+1) ≤
      3^(l-1) * ((n-l).factorial : ℝ) / (l.factorial * 6^l * ((n+1).factorial : ℝ))) :
    ∀ n, l ≤ n → S n - P ≤ envelope l * scale l n := by
  exact BirthWidth.truncate l hl S P hP hS

theorem sharp (l : ℕ) (hl : 0 < l) (S : ℕ → ℝ) (P C : ℝ) (hP : Tendsto S atTop (𝓝 P))
    (hS : Tendsto (fun n => (S n - S (n+1)) / (scale l n - scale l (n+1))) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (S n - P) * (n : ℝ)^l) atTop (𝓝 C) := by
  exact BirthWidth.sharp l hl S P C hP hS

end BirthWidthChallenge
