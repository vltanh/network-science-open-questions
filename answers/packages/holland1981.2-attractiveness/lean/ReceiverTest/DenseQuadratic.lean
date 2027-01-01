module

public import ReceiverTest.DenseGrid

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C q : ℝ}

def qMax (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (f : Bool) :=
  ‖quadraticFit x b f A‖^2

def sGrid (x : Fin n → ℝ) (b : ℝ) (w : Effects n) : Grid n :=
  fun i j => slope (x i) (x j) b (sh w i j) (sh w j i)

def quadGrid (x : Fin n → ℝ) (b : ℝ) (w : Effects n) : Grid n :=
  fun i j => curvature (x i) (x j) b (sh w i j) (sh w j i)

lemma score_eq (hr : regular x b c C q) (A : Digraph n) :
    quadraticScore x b A = qMax x b A true - qMax x b A false := by
  rw [quadraticScore, full_sSup hr, sender_sSup hr]; rfl

lemma mu_comm (x y b : ℝ) : muProb y x b = muProb x y b := by
  unfold muProb denom; ring

lemma inner_slope (hr : regular x b c C q) (w v : Effects n) :
    ⟪design x b w, design x b v⟫ = off (fun i j => sGrid x b w i j * sh v i j) := by
  let g := fun i j => sGrid x b w i j * sh v i j
  have h : off (quadGrid x b (w+v)) - off (quadGrid x b w) - off (quadGrid x b v) =
      off (fun i j => 2*(g i j + g j i)) := by
    rw [← offSub, ← offSub]
    refine off_congr fun i j _ => ?_
    simp only [g, quadGrid, sGrid, sh, slope, curvature, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [mu_comm (x i) (x j)]
    ring
  rw [off_mul, offAdd, reverse g] at h
  have k (u : Effects n) : ‖design x b u‖^2 = off (quadGrid x b u) / 2 :=
    norm_design_sq hr u
  have a := k (w+v)
  rw [map_add, norm_add_sq_real, k w, k v] at a
  change _ = off g
  linarith only [a,h]

lemma exact_match (hr : regular x b c C q) (A : Digraph n)
    {f : Bool} {w : Effects n} (hw : design x b w = quadraticFit x b f A) :
    arcMatch (centeredArc x b A) (sGrid x b w) f := by
  intro v hv
  have hv' := (mem_space_iff (x := x) (b := b) f (design x b v)).mpr ⟨v,hv,rfl⟩
  rw [← inner_slope hr, hw, quadraticFit, projection_inner _ _ _ hv', eta_inner_design hr,
    dot_centered]
  rfl

lemma quad_form (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (w : Effects n) :
    quadraticLog x b A w.1 w.2 =
      2*dot (centeredArc x b A) w - off (quadGrid x b w)/2 := by
  rw [dot_centered]
  rfl

lemma qMax_eq (hr : regular x b c C q) (A : Digraph n)
    {f : Bool} {w : Effects n} (ha : admissible f w) (hw : design x b w = quadraticFit x b f A) :
    qMax x b A f = quadraticLog x b A w.1 w.2 := by
  rw [qMax, quadraticLog_gap hr f A w ha, hw, sub_self, norm_zero]
  simp

lemma admissible.sub {f : Bool} {w v : Effects n} (hw : admissible f w) (hv : admissible f v) :
    admissible f (w-v) := fun h => by simp [hw h,hv h]

private lemma mul_residual {a g k q : ℝ} (hq : 0 < q)
    (hg : |g| ≤ q*a) (u : ℝ) : 2*k*(g*u) - q*u^2 ≤ k^2*q*a^2 := by
  have hh : g^2 ≤ (q*a)^2 := sq_le_sq' (abs_le.mp hg).1 (abs_le.mp hg).2
  apply le_of_mul_le_mul_left _ hq
  linarith only [sq_nonneg (k*g-q*u), mul_le_mul_of_nonneg_left hh (sq_nonneg k)]

/-- The quadratic gain above a trial point is bounded by its squared margin residual. See `lem:residual`. -/
lemma quadratic_bound (hr : regular x b c C q) (A : Digraph n)
    {f : Bool} {l : Effects n} {R : Grid n} {a : ℝ} (hl : admissible f l)
    (hm : arcMatch (centeredArc x b A) R f)
    (hg : ∀ i j, i ≠ j → |R i j - sGrid x b l i j| ≤ q*a) :
    |qMax x b A f - quadraticLog x b A l.1 l.2| ≤ K c C * (n:ℝ)^2*q*a^2 := by
  obtain ⟨w,hw,he⟩ := (mem_space_iff f _).mp (quadraticFit_mem (x := x) (b := b) f A)
  let z := l-w
  have hz : admissible f z := hl.sub hw
  have hh := exact_match hr A he z hz
  let g := fun i j => (sGrid x b l i j - R i j)*sh z i j
  have hu : ‖design x b z‖^2 = off g := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [show z = l-w from rfl, map_sub]
    rw [inner_sub_left, inner_slope hr, inner_slope hr, ← hh, hm z hz]
    simp only [g, sub_mul, offSub]
  have hk := hr.K_pos
  have hq := hr.2.2.1
  have ha := off_bound' (n := n) (a := K c C ^ 2*q*a^2) (by positivity)
    (fun i j => 2*K c C*g i j - q*(sh z i j)^2) (by
      intro i j hij
      exact mul_residual hq (by rw [abs_sub_comm]; exact hg i j hij) _)
  rw [offSub, off_mul, off_mul, ← hu] at ha
  have hb : q * off (fun i j => (sh z i j)^2) ≤ K c C * ‖design x b z‖^2 := off_le hr z
  rw [qMax, quadraticLog_gap hr f A l hl, sub_sub_cancel, ← he,
    ← map_sub, abs_of_nonneg (sq_nonneg _)]
  apply le_of_mul_le_mul_left _ hk
  change K c C * ‖design x b z‖^2 ≤ _
  linarith only [ha,hb]

end Dense
end ReceiverTest
