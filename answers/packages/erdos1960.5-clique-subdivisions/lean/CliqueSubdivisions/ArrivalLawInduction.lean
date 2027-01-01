module

public import CliqueSubdivisions.ArrivalLawProjection

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {m : ℕ} {D : Fin (m+1) → ℕ} {a : Fin (m+1) → ℝ} {j : Fin (m+1)}
    {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {w : ∀ n, Ω n → ℝ} {X : ∀ n, Ω n → Fin (m+1) → ℕ}

def coefficients (l : ℝ) : ℕ → ℝ
  | 0 => 1
  | b+1 => l * coefficients l b / (b+1:ℝ)

lemma coefficients_nonneg {l : ℝ} (hl : 0 ≤ l) (b : ℕ) : 0 ≤ coefficients l b := by
  induction b with
  | zero => exact zero_le_one
  | succ b ih => rw [coefficients];positivity

lemma divide_succ {f : ℕ → ℝ} {b : ℕ}
    (h : Tendsto (fun n => (b+1:ℝ)*f n) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hh := h.div_const (b+1:ℝ)
  rw [zero_div] at hh
  exact hh.congr (fun _ => mul_div_cancel_left₀ _ (by positivity))

lemma propagate {l : ℝ} (f : ℕ → ℕ → ℝ)
    (h : ∀ b : ℕ, Tendsto (fun n => (b+1:ℝ)*f (b+1) n - l * f b n) atTop (𝓝 0))
    (b : ℕ) :
    Tendsto (fun n => f b n - coefficients l b * f 0 n) atTop (𝓝 0) := by
  induction b with
  | zero => simp [coefficients]
  | succ b ih =>
    have hh := (h b).add (ih.const_mul l)
    rw [mul_zero,add_zero] at hh
    refine divide_succ (b := b) (hh.congr ?_)
    intro n
    rw [coefficients]
    field_simp
    ring

lemma start_class (ha : ∀ i, 0 ≤ a i) (hw : ∀ n x, 0 ≤ w n x)
    (hm : ∀ n x i j, i ≤ j → D i = D j → X n x i ≤ X n x j)
    (hr : Recurrence D a w X) (hj : Last D j)
    (ht : Tails w X j (∑ i ∈ group D j, a i))
    (E : (Fin (m+1) → ℕ) → Prop)
    (hE : Tendsto (errorAt D a w X (fun z => E (before D (D j) z))) atTop (𝓝 0)) :
    Tendsto (errorAt D a w X (atCount j 0 (fun y => E (truncate D (D j) y))))
      atTop (𝓝 0) := by
  rw [error_empty hj hm]
  let l := ∑ i ∈ group D j, a i
  let P := fun z => E (before D (D j) z)
  have hl : 0 ≤ l := sum_nonneg fun i _ => ha i
  apply ht.zero_error hw ha (coefficients l) (coefficients_nonneg hl) rfl hE
  exact propagate (fun b => errorAt D a w X (atCount j b P)) (fun b => earlier_error ha hr hj b E)

/-- At fixed final count the shifted events are tests on the same truncated vector. -/
lemma step_class (ha : ∀ i, 0 ≤ a i) (hw : ∀ n x, 0 ≤ w n x)
    (hm : ∀ n x i j, i ≤ j → D i = D j → X n x i ≤ X n x j)
    (hr : Recurrence D a w X) (hj : Last D j)
    (ht : Tails w X j (∑ i ∈ group D j, a i))
    (hE : ∀ E : (Fin (m+1) → ℕ) → Prop,
      Tendsto (errorAt D a w X (fun z => E (before D (D j) z))) atTop (𝓝 0))
    (b : ℕ) (E : (Fin (m+1) → ℕ) → Prop) :
    Tendsto (errorAt D a w X (atCount j b (fun y => E (truncate D (D j) y))))
      atTop (𝓝 0) := by
  induction b generalizing E with
  | zero => exact start_class ha hw hm hr hj ht E (hE E)
  | succ b ih =>
    have h := tendsto_finsetSum (group D j) (fun i _ =>
      (ih (fun z => E (z + jumpAt D i))).const_mul (a i))
    simp only [mul_zero,sum_const_zero] at h
    have h' := (recurrence_error ha hr hj b E).add h
    rw [add_zero] at h'
    refine divide_succ (b := b) (h'.congr ?_)
    intro n
    exact sub_add_cancel _ _

lemma degree_limit (ha : ∀ i, 0 ≤ a i) (hw : ∀ n x, 0 ≤ w n x)
    (hs : ∀ n, ∑ x, w n x = 1)
    (hm : ∀ n x i j, i ≤ j → D i = D j → X n x i ≤ X n x j)
    (ht : ∀ j, Last D j → Tails w X j (∑ i ∈ group D j, a i))
    (hr : Recurrence D a w X) (d : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) :
    Tendsto (errorAt D a w X (fun z => E (before D d z))) atTop (𝓝 0) := by
  induction d generalizing E with
  | zero =>
    have hh (n) : errorAt D a w X (fun z => E (before D 0 z)) n = 0 := by
      simp only [errorAt,observed,before_zero,law_total]
      by_cases he : E 0 <;> simp [prob,he,hs]
    exact tendsto_const_nhds.congr (fun n => (hh n).symm)
  | succ d ih =>
    rw [before_succ]
    by_cases hd : ∃ i, D i = d
    · obtain ⟨j,rfl,hj⟩ := last_exists hd
      apply (ht j hj).sum_error hw ha
      exact fun b => step_class ha hw hm hr hj (ht j hj) ih b E
    rw [before_no_group hd]
    exact ih E

end

end CliqueSubdivisions.Arrival
