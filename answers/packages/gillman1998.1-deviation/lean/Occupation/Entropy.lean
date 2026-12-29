module

public import Occupation.Windows

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Occupation

variable {V : Type}

private theorem localBound (p q u : ℝ) (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) :
    -Real.log u * q ≤ q * Real.log (q / p) + Real.log 2 * q + p / u / 2 - q := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < p / u / (2 * q) by positivity)) hq.le
  rw [Real.log_div (by positivity) (by positivity), Real.log_div hp.ne' hu.ne',
    Real.log_mul (by positivity) hq.ne',
    show q * (p / u / (2 * q) - 1) = p / u / 2 - q by field_simp] at h
  rw [Real.log_div hq.ne' hp.ne']
  linarith

/-- Transfer an event between positive probability laws by relative entropy. See `thm:entropy`. -/
theorem changeLaw {X : Type} [Fintype X] (p q : X → ℝ) (E : Set X) (η K : ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hP : ∑ i, p i = 1) (hQ : ∑ i, q i = 1)
    (hη : η < 1) (hE : 1 - η ≤ mass q E) (hK : cost p q ≤ K) :
    Real.exp (-(K + Real.log 2) / (1 - η)) ≤ mass p E := by
  have hη' : 0 < 1 - η := by linarith
  have he : E.Nonempty := by
    by_contra hh
    have h : mass q E = 0 := sum_eq_zero (fun i _ ↦ ite_eq_right (fun hi ↦ hh ⟨i,hi⟩))
    linarith
  have hpos : 0 < mass p E := by
    obtain ⟨i, hi⟩ := he
    unfold mass
    refine sum_pos' (fun j _ ↦ ?_) ⟨i, mem_univ i, by rw [ite_eq_left hi]; exact hp i⟩
    split
    · exact (hp j).le
    · exact le_rfl
  have hle : mass p E ≤ 1 := by
    unfold mass
    rw [← hP]
    exact sum_le_sum (fun i _ ↦ by split <;> first | exact le_rfl | exact (hp i).le)
  let z := mass p E
  have h : -Real.log z * mass q E ≤
      cost p q + Real.log 2 * (∑ i, q i) +
      ((∑ i, p i) + mass p E / z) / 2 - ∑ i, q i := by
    unfold cost mass
    simp only [div_eq_mul_inv, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    simp only [← div_eq_mul_inv]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ E
    · rw [ite_eq_left hi, ite_eq_left hi]
      linarith [localBound _ _ z (hp i) (hq i) hpos, hp i]
    · rw [ite_eq_right hi, ite_eq_right hi]
      simpa using localBound _ _ 1 (hp i) (hq i) one_pos
  rw [hP, hQ, show mass p E / z = 1 from div_self hpos.ne'] at h
  apply (Real.le_log_iff_exp_le hpos).mp
  apply (div_le_iff₀ hη').mpr
  have hz : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hpos.le hle)
  unfold z at *
  linarith [mul_le_mul_of_nonneg_left hE hz]

end Occupation
