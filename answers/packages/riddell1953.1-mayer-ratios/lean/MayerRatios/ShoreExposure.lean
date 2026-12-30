module

public import MayerRatios.ShoreCut

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f v : Space d → ℝ} {A D : Set (Space d)}
    {w : Scene d → Space d → ℝ} {z t : ℝ}

/-- A record of the particles seen in a subregion. -/
structure Trace (f : Space d → ℝ) (D A : Set (Space d)) (w : Scene d → Space d → ℝ) :
    Prop where
  meas : Measurable (Function.uncurry w)
  bounds : ∀ Y x, avail f Y x ≤ w Y x ∧ w Y x ≤ 1
  init : ∀ x, w ⟨0,Fin.elim0⟩ x = 1
  step : ∀ Y, ∀ x ∈ D, ∀ y,
    w (addPoint x Y) y = w Y y * (if x ∈ A then 1 - f (x-y) else 1)

def seen (f : Space d → ℝ) (A : Set (Space d)) (Y : Scene d) (x : Space d) :=
  ∏ i, if Y.2 i ∈ A then 1 - f (x-Y.2 i) else 1

lemma traceFull (hf : Repulsive f) (D : Set (Space d)) : Trace f D D (avail f) := by
  refine ⟨avail_meas hf measurable_fst measurable_snd,
    fun Y x => ⟨le_rfl,(availLimits hf Y x).2⟩,fun x => by simp [avail],?_⟩
  intro Y x hx y
  rw [ite_eq_left hx, availAdd hf]

lemma traceSeen (hf : Repulsive f) (D : Set (Space d)) (ha : MeasurableSet A) :
    Trace f D A (seen f A) := by
  constructor
  · refine mult_meas (Y:=fun p : Scene d × Space d => p.1) measurable_fst
      (b:=fun p y => if y ∈ A then 1 - f (p.2-y) else 1) ?_
    exact Measurable.ite (measurable_snd ha) (measurable_const.sub
      (hf.meas.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))) measurable_const
  · intro Y x
    refine ⟨Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr (hf.le_one _)) ?_,prod_le_one₀ ?_ ?_⟩
    · intro i _
      split_ifs
      · exact le_rfl
      exact sub_le_self _ (hf.nonneg _)
    · intro i _
      split_ifs
      · exact sub_nonneg.mpr (hf.le_one _)
      exact zero_le_one
    · intro i _
      split_ifs
      · exact sub_le_self _ (hf.nonneg _)
      exact le_rfl
  · intro x
    simp [seen]
  · intro Y x _ y
    let b := fun u => if u ∈ A then 1 - f (y-u) else 1
    change factors b (addPoint x Y) = factors b Y * _
    rw [factors_cons, mul_comm]
    simp [b, ← hf.even (x-y), neg_sub]

def localWeight (A : Set (Space d)) (w : Scene d → Space d → ℝ) (Y : Scene d)
    (x : Space d) := mask A x * w Y x

def rest (A : Set (Space d)) (w : Scene d → Space d → ℝ) (z t : ℝ) (Y : Scene d)
    (x : Space d) := (z-t) * localWeight A w Y x

def futureZ (f : Space d → ℝ) (A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z t : ℝ) (Y : Scene d) := part f (rest A w z t Y)

def changeZ (f : Space d → ℝ) (A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z t : ℝ) (Y : Scene d) := response f (rest A w z t Y) (localWeight A w Y)

def insertRatio (f : Space d → ℝ) (A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z t : ℝ) (Y : Scene d) (x : Space d) :=
  part f (blocked f (rest A w z t Y) x) / futureZ f A w z t Y

lemma Trace.unit (hw : Trace f D A w) (hf : Repulsive f) (Y : Scene d) (x : Space d) :
    0 ≤ w Y x ∧ w Y x ≤ 1 :=
  ⟨(availLimits hf Y x).1.trans (hw.bounds Y x).1, (hw.bounds Y x).2⟩

lemma Trace.localField (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A) (Y : Scene d) :
    Field (localWeight A w Y) :=
  ha.unit.mult (hw.meas.comp (measurable_const.prodMk measurable_id)) (hw.unit hf Y)

lemma Trace.field (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (ht : t ≤ z) (Y : Scene d) :
    Field (rest A w z t Y) :=
  (hw.localField hf ha Y).times (sub_nonneg.mpr ht)

lemma Trace.local_le (hw : Trace f D A w) (Y : Scene d) :
    localWeight A w Y ≤ mask A := fun x =>
  mul_le_of_le_one_right (maskLimits A x).1 (hw.bounds Y x).2

lemma Trace.le (hw : Trace f D A w) (ht : t ∈ Set.Icc 0 z) (Y : Scene d) :
    rest A w z t Y ≤ flat A z :=
  fun x => mul_le_mul_of_nonneg_left (hw.local_le Y x) (sub_nonneg.mpr ht.2) |>.trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) (maskLimits A x).1)

lemma Trace.max (hw : Trace f D A w) (ht : t ≤ z) (Y : Scene d) (x : Space d) :
    rest A w z t Y x ≤ z-t :=
  mul_le_of_le_one_right (sub_nonneg.mpr ht) ((hw.local_le Y x).trans (maskLimits A x).2)

end
end MayerRatios.Shore
