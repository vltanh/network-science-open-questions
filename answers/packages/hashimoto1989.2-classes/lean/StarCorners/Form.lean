module

public import StarCorners.Stars

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace StarCorners

private lemma offDiagonal (Y : Mat) (hi : irreducible E Y) (i j : Fin 2) (h : i ≠ j) :
    Y i j ≠ 0 := by
  intro hz
  let W := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i)
  have stable (X : Mat) (hx : X i j = 0) : ∀ v ∈ W, X.mulVec v ∈ W := by
    intro v hv
    change v i = 0 at hv
    change X.mulVec v i = 0
    unfold Matrix.mulVec dotProduct
    apply sum_eq_zero
    intro k _
    have hc : k = i ∨ k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rcases hc with rfl | rfl <;> simp [hv, hx]
  have he : E i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all [E]
  rcases hi W (stable E he) (stable Y hz) with hb | ht
  · have hm : (Pi.single j 1 : Fin 2 → ℂ) ∈ W := by
      change (Pi.single j 1 : Fin 2 → ℂ) i = 0
      simp [h]
    have hh := congrFun ((Submodule.eq_bot_iff W).mp hb _ hm) j
    simp at hh
  · have hm : (1 : Fin 2 → ℂ) ∈ W := by rw [ht]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from hm)

/-- A common invariant line must be a coordinate axis. See `lem:axes`. -/
theorem axisTest (Y : Mat) : irreducible E Y ↔ Y 0 1 ≠ 0 ∧ Y 1 0 ≠ 0 := by
  constructor
  · intro hi
    exact ⟨offDiagonal Y hi 0 1 (by decide), offDiagonal Y hi 1 0 (by decide)⟩
  rintro ⟨hb, hd⟩ W hE hY
  let u : Fin 2 → ℂ := ![1,0]
  let w : Fin 2 → ℂ := ![0,1]
  have left (v : Fin 2 → ℂ) (hv : v ∈ W) (hn : v 0 ≠ 0) : u ∈ W := by
    have he : (v 0)⁻¹ • E.mulVec v = u := by
      ext i
      fin_cases i <;> simp [u, E, dotProduct, Fin.sum_univ_two, hn]
    rw [← he]
    exact W.smul_mem _ (hE v hv)
  have right (v : Fin 2 → ℂ) (hv : v ∈ W) (hn : v 1 ≠ 0) : w ∈ W := by
    have he : (v 1)⁻¹ • (v - E.mulVec v) = w := by
      ext i
      fin_cases i <;> simp [w, E, dotProduct, Fin.sum_univ_two, hn, Matrix.vecHead, Matrix.vecTail]
    rw [← he]
    exact W.smul_mem _ (W.sub_mem hv (hE v hv))
  by_cases hu : u ∈ W
  · have hw := right _ (hY u hu) (by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hd)
    right
    apply Submodule.eq_top_iff'.mpr
    intro x
    have he : x 0 • u + x 1 • w = x := by
      ext i; fin_cases i <;> simp [u,w]
    exact he ▸ W.add_mem (W.smul_mem (x 0) hu) (W.smul_mem (x 1) hw)
  · left
    apply (Submodule.eq_bot_iff W).mpr
    intro v hv
    have h0 : v 0 = 0 := by by_contra hh; exact hu (left v hv hh)
    have h1 : v 1 = 0 := by
      by_contra hh
      exact hu (left _ (hY w (right v hv hh)) (by
        simpa [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hb))
    ext i
    fin_cases i <;> simp [h0, h1]

/-- A diagonal change of basis normalizes the upper right entry. See `lem:normal`. -/
theorem normalize (Y : Mat) (hy : Y * Y = Y) (hs : irreducible E Y) :
    Y 0 0 ≠ 0 ∧ Y 0 0 ≠ 1 ∧ Y 0 1 ≠ 0 ∧
    change (Y 0 1) * Y = F (Y 0 0) * change (Y 0 1) := by
  obtain ⟨hb, hd⟩ := (axisTest Y).mp hs
  have h0 := congrFun (congrFun (show (Y*Y : Mat) = Y from hy) 0) 0
  have h1 := congrFun (congrFun (show (Y*Y : Mat) = Y from hy) 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  have hD : Y 0 1 * Y 1 0 = Y 0 0 * (1 - Y 0 0) := by linear_combination h0
  have hg : Y 0 0 * (1 - Y 0 0) ≠ 0 := hD ▸ mul_ne_zero hb hd
  have ht : Y 1 1 = 1 - Y 0 0 := by
    apply mul_left_cancel₀ hb
    linear_combination h1
  refine ⟨left_ne_zero_of_mul hg, fun e => hg (by simp [e]), hb, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [change, F, Matrix.mul_apply, Fin.sum_univ_two, hD, ht]
  ring

/-- The normal pair consists of idempotents with the indicated corner and irreducibility. See `lem:standard`. -/
theorem standard (c : ℂ) :
    E * E = E ∧ F c * F c = F c ∧ E * F c * E = c • E ∧
    (irreducible E (F c) ↔ c ≠ 0 ∧ c ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F, E, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [axisTest]
    simp [F, sub_eq_zero, @eq_comm ℂ 1 c]

end StarCorners
