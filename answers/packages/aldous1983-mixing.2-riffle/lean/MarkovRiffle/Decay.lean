module

public import MarkovRiffle.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkovRiffle

/-- Two-step energy loss and one potential with local control give a strict contraction. See `lem:drift`. -/
theorem drift (A C E W E' W' g : ℝ) (ha : 1 ≤ A) (hc : 1 ≤ C)
    (he : 0 ≤ E) (hw : 0 ≤ W) (hdrop : E' ≤ E - g)
    (hpot : W' ≤ 91 / 100 * W + C * E) (hcontrol : E ≤ W / (100 * C) + A * g) :
    potential E' W' (1 / (2 * A * C)) ≤
      (1 - 1 / (20 * A)) * potential E W (1 / (2 * A * C)) := by
  have ha' : 0 < A := by linarith
  have hc' : 0 < C := by linarith
  unfold potential
  field_simp at hcontrol ⊢
  have h1 := mul_le_mul_of_nonneg_left hdrop (show 0 ≤ A * A * C by positivity)
  have h2 := mul_le_mul_of_nonneg_left hpot ha'.le
  have h3 := mul_le_mul_of_nonneg_left hcontrol ha'.le
  have h4 := mul_nonneg (show 0 ≤ A - 1 by linarith) hw
  linarith [show 0 ≤ A * C * E by positivity]

/-- Iteration gives a geometric upper bound for the conditional squared energy. See `thm:decay`. -/
theorem decay (A C : ℝ) (ha : 1 ≤ A) (hc : 1 ≤ C) (E W g : ℕ → ℝ)
    (he : ∀ t, 0 ≤ E t) (hw : ∀ t, 0 ≤ W t)
    (hdrop : ∀ t, E (t + 1) ≤ E t - g t)
    (hpot : ∀ t, W (t + 1) ≤ 91 / 100 * W t + C * E t)
    (hcontrol : ∀ t, E t ≤ W t / (100 * C) + A * g t) (k : ℕ) :
    E k ≤ (1 - 1 / (20 * A)) ^ k * potential (E 0) (W 0) (1 / (2 * A * C)) := by
  have ha' : 0 < A := by linarith
  have hc' : 0 < C := by linarith
  have hq : 0 ≤ 1 - 1 / (20 * A) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have aux (t : ℕ) : potential (E t) (W t) (1 / (2 * A * C)) ≤
      (1 - 1 / (20 * A)) ^ t * potential (E 0) (W 0) (1 / (2 * A * C)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_assoc (1 - 1 / (20 * A))]
      exact (drift A C _ _ _ _ _ ha hc (he t) (hw t) (hdrop t) (hpot t) (hcontrol t)).trans
        (mul_le_mul_of_nonneg_left ih hq)
  apply le_trans _ (aux k)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hw k))

/-- The expected total variation of a single conditional position is bounded by its mean energy. See `lem:tag`. -/
theorem tag {Ω ι : Type} [Fintype Ω] [Fintype ι] (P : Law Ω) (x : Ω → ι → ℝ) :
    (P.avg (fun ω => (∑ i, |x ω i|) / 2)) ^ 2 ≤
      (Fintype.card ι : ℝ) / 4 * P.avg (fun ω => ∑ i, (x ω i) ^ 2) := by
  let z (ω : Ω) := (∑ i, |x ω i|) / 2
  have bound (ω : Ω) : z ω ^ 2 ≤ (Fintype.card ι : ℝ) / 4 * ∑ i, (x ω i) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) (fun i => |x ω i|)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
    unfold z
    linarith
  have h := sum_nonneg (s := univ) (f := fun ω => P.p ω * (z ω - P.avg z) ^ 2)
    (fun ω _ => mul_nonneg (P.pos ω) (sq_nonneg _))
  have hc : P.avg z ^ 2 ≤ ∑ ω, P.p ω * (z ω) ^ 2 := by
    simp_rw [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
      show ∀ ω, P.p ω * (2 * z ω * P.avg z) = (P.p ω * z ω) * (2 * P.avg z)
        from fun _ => by ring] at h
    rw [← sum_mul, ← sum_mul, P.total] at h
    unfold Law.avg at *
    linarith
  refine hc.trans ?_
  unfold Law.avg
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound ω) (P.pos ω)

/-- A lower bound on seed probabilities bounds the size of their image. See `lem:support`. -/
theorem support {Ω ι : Type} [Fintype Ω] [Fintype ι] (P : Law Ω) (f : Ω → ι)
    (A : Finset Ω) (u : ℝ) (hu : 0 < u) (h : ∀ ω ∈ A, u ≤ P.p ω) :
    ∃ D : Finset ι, (∑ ω ∈ A, P.p ω) ≤ (∑ ω, if f ω ∈ D then P.p ω else 0) ∧
      (#D : ℝ) * u ≤ 1 := by
  refine ⟨A.image f, ?_, ?_⟩
  · refine (sum_le_sum (s := A) (g := fun ω => if f ω ∈ A.image f then P.p ω else 0)
      (fun ω hw => ?_)).trans (sum_le_univ_sum_of_nonneg (fun ω => ?_))
    · simp [mem_image_of_mem f hw]
    · split
      · exact P.pos _
      · exact le_rfl
  · calc
      _ ≤ (#A : ℝ) * u := mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) hu.le
      _ = ∑ _ω ∈ A, u := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ A, P.p ω := sum_le_sum h
      _ ≤ ∑ ω, P.p ω := sum_le_univ_sum_of_nonneg P.pos
      _ = 1 := P.total

end MarkovRiffle
