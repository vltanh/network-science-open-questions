module

public import Entrance.InverseMonitor

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

open ProfileLaw

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m r k : ℕ} {s u h t : ℝ} {B : Ω → ℝ → ℝ} {A : GraphArray}
  {F : (Fin m → ℝ) → ℝ}

def cum {n : ℕ} (v : Coordinates n) (j : ℕ) :=
  ∑ i : Fin n, if i.val < j then v i else 0

def subgrid (j : ℕ) (v : Coordinates (r * (k+1)^2)) :=
  (range ((k+1)^2+1)).sup' (index_nonempty _) fun i => cum v (i*(j+1))

def output (r : ℕ) (h : ℝ) (k : ℕ) (s : ℝ) (v : Coordinates (r * (k+1)^2)) :=
  h * ∑ j ∈ range r, gate k s (subgrid (r := r) (k := k) j v)

def outputs (r : ℕ) (h : ℝ) (k : ℕ) (s : Fin m → ℝ) (v : Coordinates (r * (k+1)^2)) :=
  fun i => output r h k (s i) v

theorem cum_cont (n j : ℕ) : Continuous (fun v : Coordinates n => cum v j) := by
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases hi : i.val < j
  · simp only [hi,↓reduceIte]
    exact PiLp.continuous_apply _ _ _
  · simp only [hi,↓reduceIte]
    exact continuous_const

theorem outputs_cont (r : ℕ) (h : ℝ) (k : ℕ) (s : Fin m → ℝ) :
    Continuous (outputs r h k s) := by
  refine continuous_pi_iff.mpr fun i => continuous_const.mul
    (continuous_finsetSum (range r) fun j _ => ?_)
  have hg : Continuous (gate k (s i)) := by unfold gate; fun_prop
  exact hg.comp (Continuous.finset_sup'_apply (index_nonempty _) (fun _ _ => cum_cont _ _))

theorem output_bound (hh : 0 ≤ h) (r k : ℕ) (s : ℝ) (v : Coordinates (r * (k+1)^2)) :
    |output r h k s v| ≤ r*h := by
  let g j := gate k s (subgrid (r := r) (k := k) j v)
  have hl : 0 ≤ ∑ j ∈ range r, g j := sum_nonneg fun _ _ => (gate_range _ _ _).1
  have hu : (∑ j ∈ range r, g j) ≤ (r:ℝ) := by
    refine (sum_le_sum (fun _ _ => (gate_range _ _ _).2)).trans_eq ?_
    simp
  rw [output,abs_of_nonneg (mul_nonneg hh hl),mul_comm]
  exact mul_le_mul_of_nonneg_right hu hh

theorem cum_eq {n j : ℕ} (hj : j ≤ n) (h : ℝ) (x : ℝ → ℝ) (h₀ : x 0 = 0) :
    cum (vector n h x) j = x ((j:ℝ)*h) := by
  change (∑ i : Fin n, if i.val < j then difference x h i else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then difference x h i else 0),← sum_filter]
  have hf : (range n).filter (· < j) = range j := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp fun hi => lt_of_lt_of_le hi hj
  rw [hf]
  have ht (i : ℕ) : difference x h i =
      x ((↑(i+1):ℝ)*h) - x ((i:ℝ)*h) := by
    simp [difference,add_mul]
  simp_rw [ht,sum_range_sub (fun i : ℕ => x ((i:ℝ)*h))]
  simp [h₀]

theorem subgrid_eq {j : ℕ} (hj : j < r) (h : ℝ) (k : ℕ) (x : ℝ → ℝ) (h₀ : x 0 = 0) :
    subgrid (r := r) (k := k) j (vector (r*(k+1)^2) (mesh h (k+1)) x) =
      grid ((k+1)^2) (mesh (time h j) (k+1)) x := by
  refine sup'_congr _ rfl fun i hi => ?_
  have hle : i*(j+1) ≤ r*(k+1)^2 := by
    rw [mul_comm i]
    exact Nat.mul_le_mul hj (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [cum_eq hle _ x h₀]
  congr 1
  unfold mesh time
  push_cast
  ring

theorem outputs_eq (r : ℕ) (h : ℝ) (k : ℕ) (s : Fin m → ℝ) (x : ℝ → ℝ) (h₀ : x 0 = 0) :
    outputs r h k s (vector (r*(k+1)^2) (mesh h (k+1)) x) = monitors r h k s x := by
  funext i
  unfold outputs output monitors monitor
  refine congrArg (h * ·) (sum_congr rfl fun j hj => ?_)
  rw [subgrid_eq (mem_range.mp hj) h k x h₀]

end Inverse

end Forward
end Entrance
