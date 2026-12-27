module

public import TreeCounts.Laplacian

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ}

omit [DecidableEq V] in
lemma energy_zero (h : energy A ≤ 0) : A = 0 := by
  ext i j
  have h1 := single_le_sum (f := fun i => ∑ j, A i j ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have h2 := single_le_sum (f := fun j => A i j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [Matrix.zero_apply]
  have : (A i j)^2 ≤ 0 := h2.trans (h1.trans h)
  nlinarith [sq_nonneg (A i j)]

theorem strict_centre (h : V) (hp : ∀ i, 0 < p i) (ha : Feasible p A)
    (he : A ≠ centre p) : count h A < count h (centre p) := by
  by_contra! hn
  have hf := centre_feasible p
  have ht := (compare_counts hp hf ha h).mp hn
  have hz : deviation p (centre p) = 0 := by ext; simp [deviation]
  have hs : energy (deviation p (centre p)) ≤ 4 * 0 := by simp [hz,energy]
  have hu := (energy_comparison (normalized_psd hp ha) (dev_symm hf)
    (dev_trace ha) (dev_trace hf) ht hs (by norm_num)).1
  have h0 := energy_zero (hu.trans (by norm_num))
  apply he
  ext i j
  have hij := congrArg (fun M : Matrix V V ℝ => M i j) h0
  change (A i j - centre p i j) / (p i * p j) = 0 at hij
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hij).resolve_right (mul_pos (hp i) (hp j)).ne')

noncomputable def cutoff (p : V → ℝ) (A : Matrix V V ℝ) (i j : V) : ℝ :=
  if i = j then 0 else 2 + 3/2 * (p i * p j) *
    rowLength (deviation p A) i * rowLength (deviation p A) j

lemma cutoff_symm (p : V → ℝ) (A : Matrix V V ℝ) (i j : V) :
    cutoff p A i j = cutoff p A j i := by
  by_cases e : i = j
  · rw [e]
  simp [cutoff,e,Ne.symm e]
  ring

lemma cutoff_floor (hp : ∀ i, 0 < p i) (A : Matrix V V ℝ) {i j : V} (h : i ≠ j) :
    2 ≤ cutoff p A i j := by
  rw [cutoff,ite_eq_right h]
  have := hp i
  have := hp j
  unfold rowLength
  exact le_add_of_nonneg_right (by positivity)

lemma cutoff_nn (hp : ∀ i, 0 < p i) (A : Matrix V V ℝ) (i j : V) :
    0 ≤ cutoff p A i j := by
  by_cases e : i = j
  · simp [cutoff,e]
  exact le_trans (by norm_num) (cutoff_floor hp A e)

lemma cutoff_total (A : Matrix V V ℝ)
    (he : total p * energy (deviation p A) ≤ 8 * pairs V) :
    (∑ i, ∑ j, cutoff p A i j) ≤ 16 * pairs V := by
  let f (i : V) := p i * rowLength (deviation p A) i
  have hm (i j) : cutoff p A i j ≤ 2 * (if i = j then (0:ℝ) else 1) +
      3/2 * (f i * f j) := by
    by_cases e : i = j
    · subst j
      simp only [cutoff,↓reduceIte,mul_zero,zero_add]
      nlinarith [sq_nonneg (f i)]
    simp only [cutoff,ite_eq_right e,f]
    exact le_of_eq (by ring)
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hm i j
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hs
  have ht := (sum_mul_sq_le_sq_mul_sq univ p (rowLength (deviation p A)))
  simp only [row_sq] at ht
  change (∑ i, f i)^2 ≤ total p * energy (deviation p A) at ht
  have hq := pair_sum (V := V)
  linarith only [ht.trans he,hs,hq]

end TreeCounts
