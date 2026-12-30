module

public import StarDegree.Stability

public section
open MeasureTheory Filter Set Function Topology
open StarDegree
open scoped Classical

namespace StarDegreeChallenge

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → Ω → ℝ}

theorem rows (h : KernelOK μ W) :
    AEStronglyMeasurable (degree μ W) μ ∧
    ∀ᵐ x ∂μ, Integrable (W x) μ ∧ degree μ W x ∈ Icc (0 : ℝ) 1 := by
  exact StarDegree.rows h

theorem brackets (h : KernelOK μ W) :
    0 ≤ essInf (degree μ W) μ ∧
    (∀ᵐ x ∂μ, degree μ W x ∈ Icc (essInf (degree μ W) μ) (essSup (degree μ W) μ)) ∧
    essSup (degree μ W) μ ≤ 1 := by
  exact StarDegree.brackets h

theorem envelope (h : KernelOK μ W) (p : ℕ) :
    ∀ᵐ x ∂μ, profile μ W p x ∈ Icc
      (degree μ W x ^ p + p * (degree μ W x * essInf (degree μ W) μ ^ (p-1)))
      (degree μ W x ^ p + p * (degree μ W x * essSup (degree μ W) μ ^ (p-1))) := by
  exact StarDegree.envelope h p

theorem endpoints (h : KernelOK μ W) (p : ℕ) {l u : ℝ}
    (hf : ∀ᵐ x ∂μ, profile μ W p x ∈ Icc l u) :
    let a := essInf (degree μ W) μ
    let b := essSup (degree μ W) μ
    b ^ p + p * (b * a ^ (p-1)) ≤ u ∧ l ≤ a ^ p + p * (a * b ^ (p-1)) := by
  exact StarDegree.endpoints h p hf

theorem quadratic (h : KernelOK μ W) {l u : ℝ}
    (hf : ∀ᵐ x ∂μ, profile μ W 2 x ∈ Icc l u) :
    essSup (degree μ W) μ ^ 2 - essInf (degree μ W) μ ^ 2 ≤ u - l := by
  exact StarDegree.quadratic h hf

theorem cubic (h : KernelOK μ W) {l u : ℝ}
    (hf : ∀ᵐ x ∂μ, profile μ W 3 x ∈ Icc l u) :
    (essSup (degree μ W) μ - essInf (degree μ W) μ) ^ 3 ≤ u - l := by
  exact StarDegree.cubic h hf

theorem constantProfile (h : KernelOK μ W) (p : ℕ)
    (hd : Flat μ (degree μ W)) : Flat μ (profile μ W p) := by
  exact StarDegree.constantProfile h p hd

theorem twoStar (h : KernelOK μ W) :
    Flat μ (profile μ W 2) ↔ Flat μ (degree μ W) := by
  exact StarDegree.twoStar h

theorem threeStar (h : KernelOK μ W) :
    Flat μ (profile μ W 3) ↔ Flat μ (degree μ W) := by
  exact StarDegree.threeStar h

theorem positiveMinimum (h : KernelOK μ W) (p : ℕ) (hp : 2 ≤ p)
    (hf : Flat μ (profile μ W p)) (hn : ¬Flat μ (degree μ W)) :
    0 < essInf (degree μ W) μ := by
  exact StarDegree.positiveMinimum h p hp hf hn

theorem crossing (p : ℕ) (hp : 4 ≤ p) :
    ∃ z : ℝ, 2 < z ∧ z < p ∧ boundary p z = 0 := by
  exact StarDegree.crossing p hp

theorem splitKernel (a : ℝ) :
    KernelOK unitMeasure (StarDegree.split a) ∧
    ∀ x y, StarDegree.split a x y = StarDegree.split a y x := by
  exact StarDegree.splitKernel a

theorem splitDegree {a : ℝ} (ha : 0 < a) (hb : a < 1) (x : ℝ) :
    degree unitMeasure (StarDegree.split a) x = if x ≤ a then 1 - a else a := by
  exact StarDegree.splitDegree ha hb x

theorem splitVaries {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) :
    ¬Flat unitMeasure (degree unitMeasure (StarDegree.split a)) := by
  exact StarDegree.splitVaries ha hb

theorem splitProfile (p : ℕ) {a : ℝ} (ha : 0 < a) (hb : a < 1) (x : ℝ) :
    profile unitMeasure (StarDegree.split a) p x =
      if x ≤ a then (1-a)^p + p * ((1-a) * a^(p-1))
      else a^p + p * (a * (1-a)^(p-1)) := by
  exact StarDegree.splitProfile p ha hb x

theorem witness (p : ℕ) (hp : 4 ≤ p) :
    ∃ W : ℝ → ℝ → ℝ, KernelOK unitMeasure W ∧ (∀ x y, W x y = W y x) ∧
      Flat unitMeasure (profile unitMeasure W p) ∧ ¬Flat unitMeasure (degree unitMeasure W) := by
  exact StarDegree.witness p hp

theorem classification (p : ℕ) (hp : 2 ≤ p) :
    (∀ W : ℝ → ℝ → ℝ, KernelOK unitMeasure W → (∀ x y, W x y = W y x) →
      Flat unitMeasure (profile unitMeasure W p) → Flat unitMeasure (degree unitMeasure W)) ↔
      p ≤ 3 := by
  exact StarDegree.classification p hp

theorem averaging (h : KernelOK μ W) {g : Ω → ℝ} (hg : UnitRange μ g) :
    Integrable (fun z : Ω × Ω => W z.1 z.2 * g z.2) (μ.prod μ) ∧
    Integrable (action μ W g) μ := by
  exact StarDegree.averaging h hg

theorem balance (h : KernelOK μ W) (hs : SymmetricAE μ W) {g : Ω → ℝ}
    (hg : UnitRange μ g) :
    (∫ x, action μ W g x ∂μ) = ∫ x, degree μ W x * g x ∂μ := by
  exact StarDegree.balance h hs hg

theorem lowerAction (h : KernelOK μ W) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, 0 ≤ action μ W (degree μ W) x ∧
      max (action μ W (degree μ W) x) (degree μ W x * r) ≤
        action μ W (fun y => max (degree μ W y) r) x := by
  exact StarDegree.lowerAction h hr

theorem scalarBound {d r t u : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hu : max t (d*r) ≤ u) :
    (d-r)^2 + 2*(d*max d r) + 2*r^2 ≤ |d^2 + 2*t - 3*r^2| + 2*u + 2*d^2 := by
  exact StarDegree.scalarBound hr ht hu

theorem stability (h : KernelOK μ W) (hs : SymmetricAE μ W)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr2 : (∫ x, degree μ W x ^ 2 ∂μ) = r^2) :
    (∫ x, (degree μ W x - r)^2 ∂μ) ≤ ∫ x, |profile μ W 2 x - 3*r^2| ∂μ := by
  exact StarDegree.stability h hs hr hr2

end StarDegreeChallenge
