module

public import MarkovRiffle.Weights

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkovRiffle

variable {Ω : Type} [Fintype Ω]

lemma avg_mono (P : Law Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    P.avg f ≤ P.avg g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.pos ω)

lemma avg_add (P : Law Ω) (f g : Ω → ℝ) :
    P.avg (fun ω => f ω + g ω) = P.avg f + P.avg g := by
  simp [Law.avg, mul_add, sum_add_distrib]

lemma avg_mul (P : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    P.avg (fun ω => a * f ω) = a * P.avg f := by
  unfold Law.avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The cost in one orientation is controlled by the second and eighth moments. See `lem:orientation`. -/
theorem orientation {Ω : Type} [Fintype Ω] (P : Law Ω) (Y : Selection Ω)
    (m r s B K : ℝ) (hr : 1 ≤ r) (hm : r + 1 ≤ m) (h : Bounds P Y r s B K) :
    Y.cost P m ≤ (13 / 50) * (6 * weight r + weight (m - r)) * s ^ 2 * Y.prob P +
      err r B K := by
  have hr' : 0 < r := by linarith
  have hb := h.nonneg
  have wr := wt_nonneg r
  let a := 13 / 50 * (6 * weight r + weight (m - r)) * s ^ 2
  let c := 2 * 100 ^ 8 * weight r * B / r ^ 4
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ P.avg (fun ω =>
        a * (if Y.use ω then (1 : ℝ) else 0) +
        312 * weight r * (Y.mass ω - s / 2) ^ 2 +
        c * (Y.len ω - r / 2) ^ 8) := by
      apply avg_mono
      intro ω
      by_cases hu : Y.use ω
      · simp only [ite_eq_left hu, mul_one]
        exact wt_split hr hm (h.len ω hu).1 (h.len ω hu).2 hb (h.point ω hu)
      · simp only [ite_eq_right hu, mul_zero, zero_add]
        positivity
    _ = a * Y.prob P + 312 * weight r * P.avg (fun ω => (Y.mass ω - s / 2) ^ 2) +
        c * P.avg (fun ω => (Y.len ω - r / 2) ^ 8) := by
      rw [avg_add, avg_add, avg_mul, avg_mul, avg_mul]
      rfl
    _ ≤ a * Y.prob P + 312 * weight r * (K * B) + c * (K * r ^ 4) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.second (by positivity)))
        (mul_le_mul_of_nonneg_left h.eighth hc)
    _ = _ := by
      unfold a c err
      field_simp
      ring

/-- Opposite arcs give a strict contraction up to their errors and endpoint correlations. See `thm:pair`. -/
theorem arcPair {Ω : Type} [Fintype Ω] (P : Law Ω) (Y Z : Selection Ω)
    (m r s B D K a : ℝ) (hr : 1 ≤ r) (hm : r + 1 ≤ m)
    (hy : Bounds P Y r s B K) (hz : Bounds P Z (m - r) (-s) D K)
    (py : Y.prob P ≤ (1 + a) / 2) (pz : Z.prob P ≤ (1 + a) / 2) :
    Y.cost P m + Z.cost P m ≤
      (91 / 100) * (1 + a) * (weight r + weight (m - r)) * s ^ 2 +
      err r B K + err (m - r) D K := by
  have h1 := orientation P Y m r s B K hr hm hy
  have h2 := orientation P Z m (m - r) (-s) D K (by linarith) (by linarith) hz
  rw [sub_sub_cancel, neg_sq] at h2
  have wr := wt_nonneg r
  have wm := wt_nonneg (m - r)
  have b1 := mul_le_mul_of_nonneg_left py
    (show 0 ≤ 13 / 50 * (6 * weight r + weight (m - r)) * s ^ 2 by positivity)
  have b2 := mul_le_mul_of_nonneg_left pz
    (show 0 ≤ 13 / 50 * (6 * weight (m - r) + weight r) * s ^ 2 by positivity)
  linarith

end MarkovRiffle
