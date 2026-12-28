module

public import PacketMix.Potential

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PacketMix

variable {V : Type} [Fintype V]

private lemma envelope {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    x ≤ potential r x ∧ potential r x ≤ 3*x := by
  have hx₁ : Real.exp (-x/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hx₂ : Real.exp (-x/r) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x/r)) hr.le
  rw [mul_add, show r * (-x/r) = -x by field_simp] at h
  unfold potential
  constructor
  · nlinarith
  · linarith [Real.add_one_le_exp (-x/2)]

private lemma exp_mean (p X : V → ℝ) (r L : ℝ) (hr : 0 < r)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∀ i, 0 ≤ X i)
    (h : ∑ i, p i * potential r (X i) ≤ L * r) :
    Real.exp (-L) ≤ ∑ i, p i * Real.exp (-X i / r) := by
  have hb : (∑ i, p i * (X i / r)) ≤ L := by
    simp_rw [← mul_div_assoc, div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ hr]
    exact (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (envelope (hx i) hr).1 (hp i)).trans h
  calc
    _ ≤ Real.exp (-L) * ∑ i, (p i * (L+1) - p i * (X i / r)) := by
      rw [sum_sub_distrib, ← sum_mul, ht]
      nlinarith [Real.exp_pos (-L)]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (L + (-X i / r)))
        (mul_nonneg (hp i) (Real.exp_pos (-L)).le)
      rw [mul_assoc _ _ (Real.exp _), ← Real.exp_add, show -L + (L + -X i / r) = -X i / r by ring] at hd
      simp only [neg_div] at hd ⊢
      linarith

/-- The potential drift forces a lower bound on accumulated contact probabilities. See `thm:visits`. -/
theorem occupation {V : Type} [Fintype V] (p : V → ℝ) (X : ℕ → V → ℝ)
    (v : ℕ → ℝ) (T : ℕ) (r a C : ℝ) (hr : 1 ≤ r) (ha : 0 < a) (hC : 0 ≤ C)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∀ t i, 0 ≤ X t i)
    (h₀ : ∀ i, X 0 i ≤ r) (hv : ∀ t, 0 ≤ v t)
    (hT : (3+C) * r^2 < a * Real.exp (-(3+C)) * T)
    (hd : ∀ t < T, (∑ i, p i * (potential r (X (t+1) i) - potential r (X t i))) ≤
      C * v t - (a/r) * ∑ i, p i * Real.exp (-X t i / r)) :
    r ≤ ∑ t ∈ range T, v t := by
  have hr' : 0 < r := by linarith
  let F := fun t => ∑ i, p i * potential r (X t i)
  let G := fun t => ∑ i, p i * Real.exp (-X t i/r)
  have hG (t : ℕ) : 0 ≤ G t := sum_nonneg fun i _ =>
    mul_nonneg (hp i) (Real.exp_pos _).le
  have he (t : ℕ) (hlt : t < T) :
      F (t+1) - F t ≤ C*v t - (a/r)*G t := by
    specialize hd t hlt
    simp_rw [mul_sub] at hd
    rw [sum_sub_distrib] at hd
    exact hd
  have hu (t : ℕ) (hle : t ≤ T) :
      F t - F 0 ≤ C*(∑ s ∈ range t, v s) - (a/r)*(∑ s ∈ range t, G s) := by
    rw [← sum_range_sub F, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun s hs => he s ((mem_range.mp hs).trans_le hle)
  have hstart : F 0 ≤ 3*r := by
    calc
      _ ≤ ∑ i, p i * (3*r) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        linarith [(envelope (hx 0 i) hr').2, h₀ i]
      _ = _ := by rw [← sum_mul, ht, one_mul]
  have hend : 0 ≤ F T := sum_nonneg fun i _ =>
    mul_nonneg (hp i) ((hx T i).trans (envelope (hx T i) hr').1)
  by_contra! h
  have hm (t : ℕ) (ht' : t ≤ T) : F t ≤ (3+C)*r := by
    have hl : (∑ s ∈ range t, v s) ≤ r :=
      (sum_le_sum_of_subset_of_nonneg (range_mono ht') (fun i _ _ => hv i)).trans h.le
    have hn : 0 ≤ ∑ s ∈ range t, G s := sum_nonneg fun i _ => hG i
    linarith [hu t ht', mul_le_mul_of_nonneg_left hl hC, mul_nonneg (div_pos ha hr').le hn]
  have hsum : T * Real.exp (-(3+C)) ≤ ∑ t ∈ range T, G t := by
    calc
      _ = ∑ _ ∈ range T, Real.exp (-(3+C)) := by simp
      _ ≤ _ := sum_le_sum fun t ht' =>
        exp_mean p (X t) _ _ hr' hp ht (hx t) (hm t (mem_range.mp ht').le)
  have hg : (3+C)*r < a/r * (T * Real.exp (-(3+C))) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hr']
    linarith
  linarith [hu T le_rfl, mul_le_mul_of_nonneg_left h.le hC,
    mul_le_mul_of_nonneg_left hsum (div_pos ha hr').le]

end PacketMix
