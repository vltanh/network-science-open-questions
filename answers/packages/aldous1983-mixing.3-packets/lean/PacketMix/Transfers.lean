module

public import PacketMix.Marginal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PacketMix

variable {V : Type} [Fintype V]

private lemma support {x m u : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m)
    (h : x ≤ 2*m) (hu : 0 < u) :
    x * Real.log u - (u-1)*m ≤ cost x m := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [cost, zero_mul, sub_zero]
    nlinarith
  have hm' : 0 < m := by linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos (mul_pos hu hm') hx)
  rw [Real.log_div (mul_pos hu hm').ne' hx.ne', Real.log_mul hu.ne' hm'.ne'] at ht
  have hl := mul_le_mul_of_nonneg_left ht hx.le
  rw [mul_sub, mul_sub, show x * (u*m/x) = u*m by field_simp] at hl
  unfold cost
  rw [Real.log_div hx.ne' hm'.ne']
  linarith

private lemma average_cost (p x m : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, 0 ≤ m i) (h : ∀ i, x i ≤ 2*m i) :
    cost (∑ i, p i*x i) (∑ i, p i*m i) ≤ ∑ i, p i*cost (x i) (m i) := by
  let X := ∑ i, p i*x i
  let M := ∑ i, p i*m i
  have hf (i : V) (_ : i ∈ univ) : 0 ≤ p i*x i := mul_nonneg (hp i) (hx i)
  have hX : 0 ≤ X := sum_nonneg hf
  change cost X M ≤ _
  rcases hX.eq_or_lt with hX | hX
  · rw [← hX, show cost 0 M = M by simp [cost]]
    refine sum_le_sum fun i hi => ?_
    have hv := single_le_sum hf hi
    have hz : p i*x i = 0 := le_antisymm (hv.trans hX.ge) (hf i hi)
    rcases mul_eq_zero.mp hz with h₁ | h₁ <;> simp [h₁, cost]
  have hl : X ≤ 2*M := by
    unfold M
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    linarith [mul_le_mul_of_nonneg_left (h i) (hp i)]
  have hM : 0 < M := by linarith
  let u := X/M
  have hu : 0 < u := div_pos hX hM
  calc
    _ = X * Real.log u - (u-1)*M := by
      have he : u * M = X := div_mul_cancel₀ _ hM.ne'
      unfold cost
      change X * Real.log u - X + M = _
      linarith
    _ ≤ _ := by
      unfold X M
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      linarith [mul_le_mul_of_nonneg_left (support (hx i) (hm i) (h i) hu) (hp i)]

/-- The fair exchange divergence is jointly convex and positively homogeneous. See `lem:convex`. -/
theorem convexity {V : Type} [Fintype V] (p x y : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    js (∑ i, p i*x i) (∑ i, p i*y i) ≤ ∑ i, p i * js (x i) (y i) := by
  let m := fun i => (x i + y i)/2
  have hm (i : V) : 0 ≤ m i := by unfold m; linarith [hx i, hy i]
  have h₁ := average_cost p x m hp hx hm (fun i => by unfold m; linarith [hy i])
  have h₂ := average_cost p y m hp hy hm (fun i => by unfold m; linarith [hx i])
  have he : ((∑ i, p i*x i) + (∑ i, p i*y i))/2 = ∑ i, p i*m i := by
    rw [div_eq_mul_inv, ← sum_add_distrib, sum_mul]
    exact sum_congr rfl fun i _ => by unfold m; ring
  unfold js
  rw [he]
  calc
    _ ≤ ((∑ i, p i * cost (x i) (m i)) + (∑ i, p i * cost (y i) (m i)))/2 :=
      by linarith
    _ = _ := by
      rw [div_eq_mul_inv, ← sum_add_distrib, sum_mul]
      exact sum_congr rfl fun i _ => by unfold m; ring

/-- Random thinning of a submodular gain retains a marginal fraction of the gain. See `lem:thin`. -/
theorem thinning {I V : Type} [DecidableEq I] [Fintype V] (G : Finset I → ℝ)
    (M : V → Finset I) (p : V → ℝ) (a : ℝ) (A : Finset I)
    (h₀ : G ∅ = 0) (hp : ∀ i, 0 ≤ p i) (hm : Monotone G)
    (h : ∀ B C : Finset I, B ⊆ C → ∀ i, i ∉ C →
      G (insert i C) - G C ≤ G (insert i B) - G B)
    (ha : ∀ i, a ≤ ∑ v, if i ∈ M v then p v else 0) :
    a * G A ≤ (∑ v, p v * G (A ∩ M v)) ∧ G A ≤ ∑ i ∈ A, G {i} := by
  induction A using Finset.induction_on with
  | empty => simp [h₀]
  | @insert i A hi ih =>
    constructor
    · let d := G (insert i A) - G A
      have hd : 0 ≤ d := sub_nonneg.mpr (hm (subset_insert i A))
      have hx (v : V) : p v * G (A ∩ M v) + (if i ∈ M v then p v else 0)*d ≤
          p v * G (insert i A ∩ M v) := by
        by_cases hv : i ∈ M v
        · have he : insert i A ∩ M v = insert i (A ∩ M v) := by
            ext j
            simp only [mem_inter, mem_insert]
            by_cases hj : j = i
            · subst j; simp [hv]
            · simp [hj]
          rw [he, ite_eq_left hv, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hp v)
          unfold d
          linarith [h _ _ (show A ∩ M v ⊆ A from inter_subset_left) i hi]
        · have he : insert i A ∩ M v = A ∩ M v := by
            ext j
            by_cases hj : j = i
            · subst j; simp [hv]
            · simp [hj]
          simp [he, hv]
      have ht := sum_le_sum (s := univ) fun v _ => hx v
      rw [sum_add_distrib, ← sum_mul] at ht
      calc
        _ = a * G A + a*d := by unfold d; ring
        _ ≤ _ := (add_le_add ih.1 (mul_le_mul_of_nonneg_right (ha i) hd)).trans ht
    · rw [sum_insert hi]
      have hx := h ∅ A (empty_subset _) i hi
      simp [h₀] at hx
      linarith [ih.2]

end PacketMix
