module

public import MayerRatios.FiniteRates

@[expose] public section

namespace MayerRatios.Finite

open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

/-- Finite regions have a zero-free closed disk, including the critical circle. -/
theorem volumeExp
    (hRec : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f →
      ∀ {D : Set (Space d)}, MeasurableSet D → volume D ≠ ⊤ →
        gasCoeff f D 0 = 1 ∧
        (∀ n : ℕ, 0 ≤ gasCoeff f D n ∧
          gasCoeff f D n ≤ (volume.real D)^n / n.factorial) ∧
        LogRates (gasCoeff f D) (fun j => (j+1:ℝ)*clusterCoeff f D (j+1)))
    (hBound : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f →
      ∀ {D : Set (Space d)}, MeasurableSet D → volume D ≠ ⊤ → ∀ n : ℕ,
        |clusterCoeff f D n| ≤ volume.real D * |mayer f n|)
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {D : Set (Space d)} (hD : MeasurableSet D) (hV : volume D ≠ ⊤)
    (z : ℂ) (hz : ‖z‖ ≤ radius f) :
    Summable (fun n => (gasCoeff f D n : ℂ) * z^n) ∧
    Summable (fun n => (clusterCoeff f D n : ℂ) * z^n) ∧
    gasSum f D z = Complex.exp (clusterSum f D z) ∧ gasSum f D z ≠ 0 ∧
    Real.exp (-(2*volume.real D / mass f)) ≤ ‖gasSum f D z‖ := by
  obtain ⟨h0,hg,hr⟩ := hRec hf hD hV
  have ha := gas_summable _ _ hg z
  obtain ⟨hb,hn⟩ := cluster_bound hd hf (hBound hf hD hV) hz
  have he : gasSum f D z = Complex.exp (clusterSum f D z) :=
    exponential h0 (show clusterCoeff f D 0 = 0 from rfl) hr ha hb
  refine ⟨ha,hb,he,by rw [he]; exact Complex.exp_ne_zero _,?_⟩
  rw [he,Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((neg_le_neg hn).trans
    (abs_le.mp (Complex.abs_re_le_norm (clusterSum f D z))).1)

end
end MayerRatios.Finite
