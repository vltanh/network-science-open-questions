module

public import MayerRatios.RodsAtomPin

@[expose] public section

namespace MayerRatios.Rods.Atomic

open Filter Finset MeasureTheory
open scoped Classical
noncomputable section

variable {τ : Measure ℝ} {n : ℕ} {b : ℝ}

def mixed (μ : Measure Axis) (x : Axis) (b : ℝ) (k : ℕ) (i : Fin n) :=
  if i.val < k then extend x b μ else μ

variable (μ : Measure Axis) [IsFiniteMeasure μ] (x : Axis)

lemma mixed_finite (b : ℝ) (k : ℕ) (i : Fin n) :
    IsFiniteMeasure (mixed μ x b k i) := by
  unfold mixed
  split
  · exact extend_finite x b μ
  infer_instance

omit [IsFiniteMeasure μ] in
lemma erase_index (b : ℝ) (i : Fin (n+1)) :
    (fun j => mixed μ x b (i.val+1) (i.succAbove j)) =
      fun j => mixed μ x b i.val (i.succAbove j) := by
  funext j
  have hn := i.succAbove_ne j
  unfold mixed
  exact if_congr (by omega) rfl rfl

omit [IsFiniteMeasure μ] in
lemma slice_atom (ht : Thresholds 1 τ) (b : ℝ) (i : Fin (n+1)) :
    slice τ (fun j => mixed μ x b i.val (i.succAbove j)) x =
      raw τ (fun _ : Fin n => tilt τ x μ) := by
  unfold slice
  congr 1
  funext j
  simp only [mixed]
  split
  · exact tilt_extend ht x b μ
  rfl

/-- Each coordinate contributes the same increment when its measure gains the atom. -/
lemma increase (ht : Thresholds 1 τ) (hb : 0 ≤ b) (i : Fin (n+1)) :
    raw τ (mixed (n := n+1) μ x b (i.val+1)) =
      raw τ (mixed (n := n+1) μ x b i.val) +
        b * raw τ (fun _ : Fin n => tilt τ x μ) := by
  let : ∀ j : Fin (n+1), IsFiniteMeasure (mixed μ x b (i.val+1) j) :=
    mixed_finite μ x b (i.val+1)
  let : ∀ j : Fin (n+1), IsFiniteMeasure (mixed μ x b i.val j) :=
    mixed_finite μ x b i.val
  have he₁ : mixed μ x b (i.val+1) i = extend x b μ := ite_eq_left i.val.lt_succ_self
  have he₂ : mixed μ x b i.val i = μ := ite_eq_right (lt_irrefl _)
  have ha := peel ht (mixed μ x b (i.val+1)) i
  have hc := peel ht (mixed μ x b i.val) i
  rw [erase_index μ x b i,he₁,extend] at ha
  rw [he₂] at hc
  obtain ⟨hp,hq⟩ := integrable_add_measure.mp ha.1
  rw [ha.2,hc.2,integral_add_measure hp hq,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal hb,smul_eq_mul,slice_atom μ x ht b i,add_comm]

lemma raw_extend (ht : Thresholds 1 τ) (hb : 0 ≤ b) (n : ℕ) :
    raw τ (fun _ : Fin (n+1) => extend x b μ) =
      raw τ (fun _ : Fin (n+1) => μ) + (n+1:ℝ) *
        (b * raw τ (fun _ : Fin n => tilt τ x μ)) := by
  have h (k : ℕ) (hk : k ≤ n+1) :
      raw τ (mixed (n := n+1) μ x b k) =
        raw τ (fun _ : Fin (n+1) => μ) + (k:ℝ) *
          (b * raw τ (fun _ : Fin n => tilt τ x μ)) := by
    induction k with
    | zero => unfold mixed; simp
    | succ k ih =>
      rw [increase μ x ht hb (⟨k,hk⟩ : Fin (n+1)),ih (by omega),Nat.cast_succ]
      ring
  have he : mixed (n := n+1) μ x b (n+1) = fun _ => extend x b μ :=
    funext fun i => ite_eq_left i.isLt
  simpa only [he,Nat.cast_succ] using h (n+1) le_rfl

lemma coefficient_raw (τ : Measure ℝ) (ν : Measure Axis) (r : ℕ) :
    coefficient ν τ none r = raw τ (fun _ : Fin r => ν) / r.factorial := by
  simp [coefficient,before,raw]

lemma coefficient_extend (ht : Thresholds 1 τ) (hb : 0 ≤ b) (n : ℕ) :
    coefficient (extend x b μ) τ none (n+1) - coefficient μ τ none (n+1) =
      b * coefficient (tilt τ x μ) τ none n := by
  rw [coefficient_raw,coefficient_raw,coefficient_raw,← sub_div,raw_extend μ x ht hb n,
    add_sub_cancel_left,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

end
end MayerRatios.Rods.Atomic
