module

public import DisjointDensity.LiftDefs
public import DisjointDensity.Mixing

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V K : Type} [Fintype V] [Field K] [Fintype K]

theorem inner_cauchy (f g : V → ℝ) :
    |∑ i, f i * g i| ≤ length₂ f * length₂ g := by
  apply le_of_sq_le_sq _ (mul_nonneg (length₂_nonneg f) (length₂_nonneg g))
  rw [sq_abs, mul_pow, length₂_sq, length₂_sq]
  exact sum_mul_sq_le_sq_mul_sq univ f g

theorem form_action (H : Kernel V) (f g : V → ℝ) :
    form H f g = ∑ i, f i * action H g i := by
  simp only [form, action, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem centered_sum [Nonempty V] (f : V → ℝ) : ∑ i, centered f i = 0 := by
  have hp : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp [centered, avg, sum_sub_distrib, mul_div_cancel₀ _ hp]

theorem centered_norm [Nonempty V] (f : V → ℝ) :
    length₂ (centered f) ≤ length₂ f := by
  apply le_of_sq_le_sq _ (length₂_nonneg f)
  rw [length₂_sq, length₂_sq]
  have h : ∑ i, f i ^ 2 = ∑ i, (centered f i ^ 2 + 2 * avg f * centered f i + avg f ^ 2) :=
    sum_congr rfl fun i _ => by unfold centered; ring
  rw [h, sum_add_distrib, sum_add_distrib, ← mul_sum, centered_sum, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem plane_action (c : K) (f : Fiber K → ℝ) (x y : K) :
    action (adjacency (plane c)) f (x,y) = ∑ u, f (u, x * u + c - y) := by
  classical
  rw [action, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single (x * u + c - y)]
  · simp [adjacency, plane]
  · intro v _ hv
    have hh : y + v - x * u ≠ c := by
      intro he
      apply hv
      calc
        _ = x * u + (y + v - x * u) - y := by ring
        _ = _ := by rw [he]
    simp [adjacency, plane, hh]
  · simp

theorem plane_degree (c : K) (p : Fiber K) :
    ∑ q, adjacency (plane c) p q = (Fintype.card K : ℝ) := by
  obtain ⟨x,y⟩ := p
  simpa [action] using (plane_action c (fun _ => 1) x y)

omit [Fintype K] in
theorem plane_sym (c : K) (p q : Fiber K) :
    adjacency (plane c) p q = adjacency (plane c) q p := by
  unfold adjacency plane
  rw [mul_comm p.1, add_comm p.2]

private theorem plane_line (f : Fiber K → ℝ) (y a b : K) (ha : a ≠ 0) :
    ∑ u, f (b, a * u + y) = ∑ v, f (b,v) := by
  let e : K ≃ K := ⟨fun u => a * u + y, fun v => (v - y) / a,
    fun u => by dsimp; field_simp; ring, fun v => by dsimp; field_simp; ring⟩
  exact Equiv.sum_comp e (fun v => f (b,v))

theorem common_lines (c : K) (f : Fiber K → ℝ) (x y : K) :
    action (adjacency (plane c)) (action (adjacency (plane c)) f) (x,y) =
      Fintype.card K * f (x,y) + (∑ p, f p) - ∑ v, f (x,v) := by
  classical
  simp only [plane_action]
  rw [sum_comm, Fintype.sum_prod_type]
  have h (b : K) : (∑ u, f (b, u * b + c - (x * u + c - y))) =
      (∑ v, f (b,v)) +
        (if x = b then (Fintype.card K : ℝ) * f (x,y) - ∑ v, f (x,v) else 0) := by
    split
    · subst b
      simp [show ∀ u, u * x + c - (x * u + c - y) = y from fun u => by ring]
    · next hb =>
        rw [add_zero, ← plane_line f y (b-x) b (sub_ne_zero.mpr (Ne.symm hb))]
        exact sum_congr rfl fun u _ => by congr 2; ring
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq]
  simp
  ring

omit [Field K] in
private theorem line_loss (f : Fiber K → ℝ) :
    0 ≤ ∑ p : Fiber K, f p * ∑ v, f (p.1, v) := by
  rw [Fintype.sum_prod_type]
  apply sum_nonneg
  intro i _
  change 0 ≤ ∑ j, f (i,j) * ∑ v, f (i,v)
  rw [← sum_mul]
  exact mul_self_nonneg _

theorem plane_contract (c : K) (f : Fiber K → ℝ) (h : ∑ p, f p = 0) :
    length₂ (action (adjacency (plane c)) f) ≤ Real.sqrt (Fintype.card K) * length₂ f := by
  let H := adjacency (plane c)
  have pair : length₂ (action H f) ^ 2 = form H (action H f) f := by
    rw [length₂_sq, form_action]; simp [sq]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (length₂_nonneg f))
  rw [mul_pow, Real.sq_sqrt (by positivity), length₂_sq f, pair, form_flip (plane_sym c),
    form_action]
  have hact (p : Fiber K) : action H (action H f) p =
      (Fintype.card K : ℝ) * f p - ∑ v, f (p.1,v) := by
    obtain ⟨x,y⟩ := p
    rw [common_lines, h, add_zero]
  change (∑ i, f i * action H (action H f) i) ≤ _
  simp only [hact, mul_sub, sum_sub_distrib]
  apply (sub_le_self _ (line_loss f)).trans_eq
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem action_uniform (a : ℝ) (f : V → ℝ) (p : V) :
    action (times a (uniform V)) f p = a * avg f := by
  simp only [action, times, uniform, ← mul_sum, avg]
  ring

/-- The incidence graph of a shifted affine plane has small discrepancy. See `lem:incidence`. -/
theorem incidence (K : Type) [Field K] [Fintype K] (c : K) :
    (∀ p, ∑ q, adjacency (plane c) p q = Fintype.card K) ∧
    Near (adjacency (plane c)) (times (Fintype.card K) (uniform (Fiber K)))
      (Real.sqrt (Fintype.card K)) := by
  refine ⟨plane_degree c, ?_⟩
  intro f g
  let A := adjacency (plane c)
  have hc (p : Fiber K) : action A (centered g) p =
      action A g p - Fintype.card K * avg g := by
    simp only [action, centered, mul_sub, sum_sub_distrib, ← sum_mul, A, plane_degree]
  rw [form_action, form_action, ← sum_sub_distrib]
  unfold A at hc
  simp only [action_uniform, ← mul_sub, ← hc]
  apply (inner_cauchy f (action A (centered g))).trans
  rw [mul_comm (Real.sqrt _), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((plane_contract c _ (centered_sum _)).trans
    (mul_le_mul_of_nonneg_left (centered_norm _) (Real.sqrt_nonneg _))) (length₂_nonneg f)

end DisjointDensity
