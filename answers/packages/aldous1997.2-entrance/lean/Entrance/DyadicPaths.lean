module

public import Entrance.DyadicTail

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

namespace Dyadic

def idx (n : ℕ) (t : ℝ≥0) := ⌊(t:ℝ)*16^n⌋₊

def snap (n : ℕ) (t : ℝ≥0) := node n (idx n t)

def extension (f : ℝ≥0 → ℝ) (t : ℝ≥0) := limUnder atTop fun n => f (snap n t)

variable {n K i j : ℕ} {s t : ℝ≥0} {f : ℝ≥0 → ℝ}

theorem snap_dist (n : ℕ) (t : ℝ≥0) : dist t (snap n t) ≤ 1/16^n := by
  have h : (0:ℝ) < 16^n := by positivity
  rw [NNReal.dist_eq]
  change |(t:ℝ) - (idx n t:ℝ)/16^n| ≤ _
  rw [sub_div' h.ne', abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_right (by
    unfold idx
    rw [abs_le]
    constructor
    · linarith [Nat.lt_floor_add_one ((t:ℝ)*16^n), Nat.floor_le (show 0 ≤ (t:ℝ)*16^n by positivity)]
    · linarith [Nat.lt_floor_add_one ((t:ℝ)*16^n)]) h.le

theorem node_refine (n i : ℕ) : node n i = node (n+1) (i * 16) := by
  apply NNReal.eq
  change (i:ℝ)/16^n = ((i * 16:ℕ):ℝ)/16^(n+1)
  push_cast
  rw [pow_succ, mul_div_mul_right _ _ (by norm_num : (16:ℝ) ≠ 0)]

theorem idx_le (ht : (t:ℝ) ≤ K) (n : ℕ) : idx n t ≤ K * 16^n := by
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  exact (Nat.floor_le (show 0 ≤ (t:ℝ)*16^n by positivity)).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))

theorem idx_refine (n : ℕ) (t : ℝ≥0) :
    idx n t * 16 ≤ idx (n+1) t ∧ idx (n+1) t ≤ idx n t * 16 + 16 := by
  unfold idx
  constructor
  · apply Nat.le_floor
    push_cast
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
  · refine le_of_lt ((Nat.floor_lt (by positivity)).mpr ?_)
    push_cast
    rw [pow_succ]
    linarith [Nat.lt_floor_add_one ((t:ℝ)*16^n)]

theorem idx_near (hst : dist s t < 1/16^n) : idx n s ≤ idx n t + 1 := by
  rw [NNReal.dist_eq, lt_div_iff₀ (by positivity)] at hst
  have he := (mul_le_mul_of_nonneg_right (le_abs_self _) (show (0:ℝ) ≤ 16^n by positivity)).trans_lt hst
  unfold idx
  refine Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr ?_)
  push_cast
  linarith [Nat.lt_floor_add_one ((t:ℝ)*16^n)]

def Regular (f : ℝ≥0 → ℝ) (K n : ℕ) :=
  ∀ j < K * 16^n, dist (f (node n j)) (f (node n (j+1))) ≤ error n

theorem walk (h : Regular f K n) (hij : i ≤ j) (hj : j ≤ K * 16^n) {b : ℕ}
    (hb : j ≤ i+b) : dist (f (node n i)) (f (node n j)) ≤ (b:ℝ)*error n := by
  refine (dist_le_Ico_sum_of_dist_le (f := fun t => f (node n t)) (d := fun _ => error n)
    hij (fun {_} _ hv => h _ (lt_of_lt_of_le hv hj))).trans ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold error; positivity)
  exact Nat.cast_le.mpr (by omega)

theorem step (h : Regular f K (n+1)) (ht : (t:ℝ) ≤ K) :
    dist (f (snap n t)) (f (snap (n+1) t)) ≤ 8 * error n := by
  rw [snap, snap, node_refine]
  obtain ⟨h₁,h₂⟩ := idx_refine n t
  refine (walk h h₁ (idx_le ht _) h₂).trans_eq ?_
  unfold error
  push_cast
  rw [pow_succ]
  ring

theorem refine_converges (h : ∀ m ≥ n, Regular f K m) (ht : (t:ℝ) ≤ K) :
    Tendsto (fun m => f (snap m t)) atTop (𝓝 (extension f t)) ∧
    dist (f (snap n t)) (extension f t) ≤ 16 * error n := by
  let g := fun m => f (snap (m+n) t)
  have hd : ∀ m, dist (g m) (g (m+1)) ≤ (8*error n)*(1/2:ℝ)^m := by
    intro m
    unfold g
    rw [show m+1+n = m+n+1 by omega]
    refine (step (h _ (by omega)) ht).trans_eq ?_
    rw [error, error, pow_add]
    ring
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num) hd)
  have ht' : Tendsto (fun m => f (snap m t)) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat n).mp hz
  unfold extension
  rw [ht'.limUnder_eq]
  refine ⟨ht',?_⟩
  have h0 := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) hd hz 0
  rw [show g 0 = f (snap n t) by simp [g], pow_zero, mul_one] at h0
  exact h0.trans_eq (by ring)

theorem extension_limit (h : Good f) (t : ℝ≥0) :
    Tendsto (fun m => f (snap m t)) atTop (𝓝 (extension f t)) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (t:ℝ)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h K)
  exact (refine_converges hn hK.le).1

theorem adjacent (h : Regular f K n) (hs : (s:ℝ) ≤ K) (ht : (t:ℝ) ≤ K)
    (hst : dist s t < 1/16^n) :
    dist (f (snap n s)) (f (snap n t)) ≤ error n := by
  rcases le_total (idx n s) (idx n t) with ht' | hs'
  · simpa [snap] using walk h ht' (idx_le ht _) (idx_near ((dist_comm _ _).le.trans_lt hst))
  · rw [dist_comm]
    simpa [snap] using walk h hs' (idx_le hs _) (idx_near hst)

theorem error_limit : Tendsto error atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem extension_continuous (h : Good f) : Continuous (extension f) := by
  refine Metric.continuous_iff.mpr fun t ε hε => ?_
  obtain ⟨K,hK⟩ := exists_nat_gt ((t:ℝ)+1)
  have ht : (t:ℝ) ≤ K := by linarith
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h K)
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop n).and (error_limit.eventually (gt_mem_nhds
    (show 0 < ε/33 by positivity)))).exists
  refine ⟨min 1 (1/16^m), by positivity, ?_⟩
  intro s hs
  obtain ⟨hs,hst⟩ := lt_min_iff.mp hs
  have hK' : (s:ℝ) ≤ K := by
    rw [NNReal.dist_eq] at hs
    linarith [(abs_lt.mp hs).2]
  have hm' : ∀ m' ≥ m, Regular f K m' := fun m' hm' => hn _ (hm.trans hm')
  have hy := (refine_converges hm' ht).2
  have hx := (refine_converges hm' hK').2
  have hz := adjacent (hm' _ le_rfl) hK' ht hst
  rw [dist_comm] at hx
  exact (dist_triangle _ _ _).trans_lt
    ((add_le_add hx ((dist_triangle _ _ _).trans (add_le_add hz hy))).trans_lt (by linarith))

end Dyadic

end Wiener
end Entrance
