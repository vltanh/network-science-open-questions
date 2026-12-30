module

public import MayerRatios.CompactMomentLimit
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

namespace MayerRatios.Slit.Compact

open Filter Topology Finset Polynomial MeasureTheory Threshold.Spectral
open scoped Classical
noncomputable section

variable {u : ℕ → ℝ} {R c : ℝ}

abbrev Interval := Set.Icc (0:ℝ) 1

def node (n k : ℕ) : Interval :=
  ⟨min ((k:ℝ)/n) 1,le_min (by positivity) zero_le_one,min_le_right _ _⟩

lemma node_val {k n : ℕ} (h : k ≤ n) : (node n k).val = k/(n:ℝ) := by
  change min ((k:ℝ)/n) 1 = _
  apply min_eq_left
  by_cases hn : n = 0
  · simp [hn]
  exact (div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast h)

/-- Even-degree Bernstein weights give finite positive measures on the unit interval. -/
def atoms (u : ℕ → ℝ) (R : ℝ) (n : ℕ) : FiniteMeasure Interval :=
  ⟨∑ k ∈ range (2*n+1), (massAt u (coordinate R) 1 (2*n) k).toNNReal •
    Measure.dirac (node (2*n) k),by infer_instance⟩

lemma atom_moment (hr : 0 < R) (hb : ∀ n, |u n| ≤ c * R^n)
    (hp : ∀ k (a : Fin k → ℝ), 0 ≤ hankel u k a) (r n : ℕ) :
    (∫ x : Interval, x.val^r ∂(atoms u R n : Measure Interval)) =
      grid u (coordinate R) 1 r (2*n) := by
  rw [atoms,FiniteMeasure.toMeasure_mk,integral_finsetSum_measure,grid]
  · refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [integral_smul_nnreal_measure,integral_dirac,node_val hk']
    exact congrArg (· * ((k:ℝ)/(2*n:ℕ))^r)
      (Real.coe_toNNReal _ (positive_mass hr hb hp _ hk'))
  intro k _
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _)

lemma atom_bound (hc : 0 < c) (hr : 0 < R) (hb : ∀ n, |u n| ≤ c * R^n)
    (hp : ∀ k (a : Fin k → ℝ), 0 ≤ hankel u k a) (n : ℕ) :
    (atoms u R n).mass ≤ c.toNNReal := by
  have hz := atom_moment hr hb hp 0 n
  simp only [pow_zero,grid,total,mul_one,integral_const,smul_eq_mul] at hz
  rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hc.le]
  change (atoms u R n : Measure Interval).real Set.univ ≤ c
  rw [hz,show functional u 1 = u 0 by simpa using monomial_value u 0]
  exact (le_abs_self _).trans (by simpa using hb 0)

/-- A weak cluster point has the prescribed transformed moments. -/
lemma unit_moment (hc : 0 < c) (hr : 0 < R) (hb : ∀ n, |u n| ≤ c * R^n)
    (hp : ∀ k (a : Fin k → ℝ), 0 ≤ hankel u k a) :
    ∃ ν : FiniteMeasure Interval, ∀ r : ℕ,
      (∫ x : Interval, x.val^r ∂(ν : Measure Interval)) = functional u (coordinate R ^ r) := by
  let f := Ultrafilter.of (atTop : Filter ℕ)
  have hx := isCompact_setOfPred_finiteMeasure_le_of_compactSpace Interval c.toNNReal
  obtain ⟨ν,_,hν⟩ := hx.ultrafilter_le_nhds' (Ultrafilter.map (atoms u R) f)
    (show ∀ᶠ n in (f : Filter ℕ), (atoms u R n).mass ≤ c.toNNReal from
      Eventually.of_forall (atom_bound hc hr hb hp))
  rw [Ultrafilter.coe_map] at hν
  have ht : Tendsto (atoms u R) (f : Filter ℕ) (𝓝 ν) := hν
  refine ⟨ν,fun r => ?_⟩
  let g : C(Interval, ℝ) := ⟨fun x => x.val^r,by fun_prop⟩
  have hv := (FiniteMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp ht
  have hn : Tendsto (fun n : ℕ => 2*n) (f : Filter ℕ) atTop := by
    refine Tendsto.mono_left ?_ (Ultrafilter.of_le _)
    exact tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hg := (grid_limit u (coordinate R) 1 r).comp hn
  rw [one_mul] at hg
  refine tendsto_nhds_unique hv (hg.congr' ?_)
  exact Eventually.of_forall fun n => (atom_moment hr hb hp r n).symm

end
end MayerRatios.Slit.Compact
