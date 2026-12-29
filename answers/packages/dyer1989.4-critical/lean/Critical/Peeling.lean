module

public import Critical.Fibres

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Critical

variable {V : Type} [Fintype V]

/-- A supported set survives a forced deletion. See `lem:survives`. -/
theorem survives (I : Type) (F : I → Fin 3 → Finset (Finset I))
    (U S : Finset I) (h : supports F S) (hs : S ⊆ U)
    (i : I) (j : Fin 3) (hf : ∀ e ∈ F i j, ¬ e ⊆ U) :
    S ⊆ U.erase i := by
  intro x hxs
  refine mem_erase.mpr ⟨?_,hs hxs⟩
  rintro rfl
  obtain ⟨e,he,hsub⟩ := h x hxs j
  exact hf e he (Subset.trans hsub hs)

/-- Small fourth-power iterates decay to zero. See `lem:contraction`. -/
theorem contraction (u : ℕ → ℝ) (hp : ∀ n, 0 ≤ u n)
    (hi : u 0 ≤ 1/4) (h : ∀ n, u (n+1) ≤ 16 * u n ^ 4) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have step (n : ℕ) (hn : u n ≤ 1/4) : u (n+1) ≤ u n * (1/4) := by
    have hh := pow_le_pow_left₀ (hp n) hn 3
    nlinarith [mul_le_mul_of_nonneg_left hh (hp n), h n]
  have bound (n : ℕ) : u n ≤ 1/4 ∧ u n ≤ (1/4)^n := by
    induction n with
    | zero => exact ⟨hi,by simpa using (show u 0 ≤ 1 by linarith)⟩
    | succ n ih =>
      have e := step n ih.1
      rw [pow_succ]
      constructor <;> linarith [ih.1, ih.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num))
    hp (fun n => (bound n).2)

end Critical
