module

public import PairedConcor.Spectrum

@[expose] public section
open Finset Filter Topology
open scoped Matrix
noncomputable section

namespace PairedConcor

variable {I : Type} [Fintype I] {R : Matrix I I ℝ}

private lemma energy_trace (A : Matrix I I ℝ) : energy A = (Aᵀ * A).trace := rfl

private lemma gram_energy (Y : Matrix I I ℝ) : energy (Yᵀ * Y) = energy (Y * Yᵀ) := by
  rw [energy_trace, energy_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm Yᵀ]
  simp only [Matrix.mul_assoc]

namespace Resolution

variable (d : Resolution R)

lemma next_lower : (∑ l, (∑ i, d.next l i ^ 2) ^ 2) ≤ energy (cosine R) := by
  have he : cosine R = d.nextᵀ * d.next := by ext i j; exact d.next_gram i j
  rw [he, gram_energy]
  unfold energy
  apply sum_le_sum
  intro l _
  have hn : ∑ i, d.next l i ^ 2 = (d.next * d.nextᵀ) l l := by
    simp [Matrix.mul_apply, sq]
  rw [hn, mass_eq]
  exact single_le_sum (f := fun k => (d.next * d.nextᵀ) k l ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ l)

lemma next_mean (h : Corr R) (i : I) :
    ∑ l, d.lam l * d.next l i ^ 2 = mass R i + d.variance i / mass R i := by
  have hv : d.variance i = (∑ l, d.lam l ^ 2 * d.X l i ^ 2) -
      2 * mass R i * (∑ l, d.lam l * d.X l i ^ 2) +
      mass R i ^ 2 * ∑ l, d.X l i ^ 2 := by
    simp only [variance, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [← d.mean, d.unit h] at hv
  have hm := h.pos i
  calc
    _ = (∑ l, d.lam l ^ 2 * d.X l i ^ 2) / mass R i := by
      rw [sum_div]
      apply sum_congr rfl
      intro l _
      simp only [next, Matrix.of_apply, div_pow, mul_pow,
        Real.sq_sqrt (d.nonneg l), Real.sq_sqrt hm.le]
      ring
    _ = _ := by rw [hv]; field_simp; ring

lemma ascent (h : Corr R) :
    energy R + 2 * (∑ i, d.variance i / mass R i) ≤ energy (cosine R) := by
  have he : (∑ l, d.lam l * ∑ i, d.next l i ^ 2) =
      energy R + ∑ i, d.variance i / mass R i := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [d.next_mean h, sum_add_distrib, energy]
  calc
    _ = 2 * (∑ l, d.lam l * ∑ i, d.next l i ^ 2) - ∑ l, d.lam l ^ 2 := by
      rw [he, ← d.potential]; ring
    _ ≤ ∑ l, (∑ i, d.next l i ^ 2) ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_le_sum fun l _ => by
        nlinarith [sq_nonneg (d.lam l - ∑ i, d.next l i ^ 2)]
    _ ≤ _ := d.next_lower

/-- The increase of the frame potential controls the total spectral variance.
See `lem:ascent`. -/
theorem gain (h : Corr R) :
    2 * d.total ≤ (Fintype.card I : ℝ) * (energy (cosine R) - energy R) := by
  have h1 : d.total ≤ (Fintype.card I : ℝ) * (∑ i, d.variance i / mass R i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hm := h.pos i
    calc
      _ = mass R i * (d.variance i / mass R i) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.mass_le i)
        (div_nonneg (d.variance_nonneg i) hm.le)
  have h2 := mul_le_mul_of_nonneg_left (d.ascent h) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith

end Resolution

private lemma between_sq {a b c q r v : ℝ} (h₁ : a ≤ c) (h₂ : c ≤ b)
    (ha : (q - a * r) ^ 2 ≤ v) (hb : (q - b * r) ^ 2 ≤ v) :
    (q - c * r) ^ 2 ≤ v := by
  obtain ⟨hal, hau⟩ := abs_le.mp (Real.abs_le_sqrt ha)
  obtain ⟨hbl, hbu⟩ := abs_le.mp (Real.abs_le_sqrt hb)
  have he : |q - c * r| ≤ √v := by
    apply abs_le.mpr
    rcases le_total 0 r with hr | hr
    · exact ⟨hbl.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right h₂ hr) _),
        (sub_le_sub_left (mul_le_mul_of_nonneg_right h₁ hr) _).trans hau⟩
    · exact ⟨hal.trans (sub_le_sub_left (mul_le_mul_of_nonpos_right h₁ hr) _),
        (sub_le_sub_left (mul_le_mul_of_nonpos_right h₂ hr) _).trans hbu⟩
  exact (sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg v)])).trans_eq
    (Real.sq_sqrt ((sq_nonneg _).trans ha))

private lemma sqrt_between {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ≤ √a * √b ∧ √a * √b ≤ b := by
  constructor
  · exact (Real.mul_self_sqrt ha).symm.trans_le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _))
  · exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (ha.trans hab))

/-- Each squared change of an entry is bounded by the total spectral variance.
See `lem:motion`. -/
theorem motion (d : Resolution R) (h : Corr R) (i j : I) :
    (cosine R i j - R i j) ^ 2 ≤ d.total := by
  have hi := (d.residual h i j).trans (d.variance_le i)
  have hj := (d.residual h j i).trans (d.variance_le j)
  rw [cross_comm, h.symm j i] at hj
  let c := √(mass R i) * √(mass R j)
  have hs : 1 ≤ c ∧ (cross R i j - c * R i j) ^ 2 ≤ d.total := by
    rcases le_total (mass R i) (mass R j) with hab | hab
    · have hh := sqrt_between (h.pos i).le hab
      exact ⟨(h.one_le i).trans hh.1, between_sq hh.1 hh.2 hi hj⟩
    · have hh := sqrt_between (h.pos j).le hab
      dsimp [c]
      rw [mul_comm (√(mass R i))]
      exact ⟨(h.one_le j).trans hh.1, between_sq hh.1 hh.2 hj hi⟩
  change (cross R i j / c - R i j) ^ 2 ≤ d.total
  have hc : 0 < c := zero_lt_one.trans_le hs.1
  rw [div_sub' hc.ne', div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ hs.1) |>.trans hs.2

/-- The fixed points of cosine iteration are characterized by a polynomial identity.
See `thm:stationary`. -/
theorem stationary_iff (h : Corr R) : cosine R = R ↔ Stationary R := by
  constructor
  · intro he i j
    obtain ⟨d⟩ := h.resolve
    have hg := d.gain h
    rw [he] at hg
    have hr := (d.residual h i j).trans (d.variance_le i)
    nlinarith
  · intro hs
    ext i j
    change cross R i j / (√(mass R i) * √(mass R j)) = R i j
    rw [hs i j]
    by_cases hz : R i j = 0
    · simp [hz]
    have he : mass R i = mass R j := by
      apply mul_right_cancel₀ hz
      rw [← hs i j, cross_comm, hs j i, h.symm j i]
    rw [he, Real.mul_self_sqrt (h.pos j).le]
    exact mul_div_cancel_left₀ _ (h.pos j).ne'

end PairedConcor
