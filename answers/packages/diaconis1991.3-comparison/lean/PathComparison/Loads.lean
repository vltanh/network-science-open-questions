module

public import PathComparison.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathComparison

lemma le_peak {I : Type} [Fintype I] [Nonempty I] (v : I → ℝ) (i : I) :
    v i ≤ peak v := le_sup' v (mem_univ i)

lemma peak_le {I : Type} [Fintype I] [Nonempty I] (v : I → ℝ) (t : ℝ)
    (h : ∀ i, v i ≤ t) : peak v ≤ t :=
  (sup'_le_iff _ _).2 fun i _ => h i

lemma peak_eq {I : Type} [Fintype I] [Nonempty I] (v : I → ℝ) :
    ∃ i, peak v = v i := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty v
  exact ⟨i, h⟩

/-- Expand one directed load by underlying edges in `lem:loads`. -/
theorem loads {P I F : Type} [Fintype P] [Fintype F]
    (p : P → ℝ) (H : P → I → Prop) (path : P → Finset F) (r : F → ℝ) (i : I) :
    row (shared p H path) r i =
      ∑ q, if H q i then p q * ∑ f ∈ path q, r f else 0 := by
  unfold row shared
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : H q i
  · simp [h, ite_mul, mul_sum, sum_ite_mem]
  · simp [h]

/-- Compare the canonical constants by row excess and available slack in `thm:compare`. -/
theorem comparison {I F : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (C : I → F → ℝ) (D r : F → ℝ) (hD : ∀ f, 0 < D f) (hr : ∀ f, 0 < r f) :
    let K := peak (fun f => D f * r f)
    let z := fun f => D f * r f / K
    profile z ∧ peak (row C r) / K = ratio (scaled C D) z ∧
      (peak (row C r) < K ↔ ∀ i, excess (scaled C D) i < slack (scaled C D) z i) ∧
      (K < peak (row C r) ↔ ∃ i, slack (scaled C D) z i < excess (scaled C D) i) := by
  intro K z
  have hk : 0 < K := by
    obtain ⟨f, e⟩ := peak_eq (fun f => D f * r f)
    rw [show K = _ from e]
    exact mul_pos (hD f) (hr f)
  have hz : profile z := by
    refine ⟨fun f => ⟨div_pos (mul_pos (hD f) (hr f)) hk,
      (div_le_one hk).2 (le_peak (fun g => D g * r g) f)⟩, ?_⟩
    obtain ⟨f, e⟩ := peak_eq (fun f => D f * r f)
    exact ⟨f, (div_eq_one_iff_eq hk.ne').2 e.symm⟩
  have collapse : ∀ i, row (scaled C D) z i = row C r i / K := by
    intro i
    unfold row scaled
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun f _ => ?_
    dsimp [z]
    have hf := hD f
    field_simp
  have eq : peak (row C r) / K = ratio (scaled C D) z := by
    unfold ratio
    apply le_antisymm
    · obtain ⟨i, e⟩ := peak_eq (row C r)
      rw [e, ← collapse]
      exact le_peak _ _
    · apply peak_le
      intro i
      rw [collapse]
      exact div_le_div_of_nonneg_right (le_peak _ _) hk.le
  have gap : ∀ i, excess (scaled C D) i - slack (scaled C D) z i =
      row (scaled C D) z i - 1 := by
    intro i
    unfold excess slack row
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
    ring
  refine ⟨hz, eq, ?_, ?_⟩
  · rw [← div_lt_one hk, eq]
    constructor
    · intro h i
      have l := (le_peak (row (scaled C D) z) i).trans_lt h
      linarith [gap i]
    · intro h
      obtain ⟨i, e⟩ := peak_eq (row (scaled C D) z)
      unfold ratio
      rw [e]
      linarith [h i, gap i]
  · rw [← one_lt_div hk, eq]
    constructor
    · intro h
      obtain ⟨i, e⟩ := peak_eq (row (scaled C D) z)
      unfold ratio at h
      rw [e] at h
      exact ⟨i, by linarith [gap i]⟩
    · rintro ⟨i, h⟩
      exact lt_of_lt_of_le (by linarith [gap i]) (le_peak (row (scaled C D) z) i)

/-- Scale a prescribed normalized profile under an arbitrary positive cap in `lem:scale`. -/
theorem realize {F : Type} [Fintype F] [Nonempty F] (D z : F → ℝ) (b : ℝ)
    (hD : ∀ f, 0 < D f) (hz : profile z) (hb : 0 < b) :
    ∃ Q : F → ℝ, (∀ f, 0 < Q f ∧ Q f ≤ b) ∧
      ∀ f, D f * (Q f)⁻¹ / peak (fun g => D g * (Q g)⁻¹) = z f := by
  let v := fun f => D f / z f
  let t := peak v / b
  have hv : ∀ f, 0 < v f := fun f => div_pos (hD f) (hz.1 f).1
  have ht : 0 < t := by
    obtain ⟨f, _⟩ := hz.2
    exact div_pos ((hv f).trans_le (le_peak v f)) hb
  let Q := fun f => v f / t
  have hr : ∀ f, D f * (Q f)⁻¹ = t * z f := by
    intro f
    have hf := hD f
    have hzf := (hz.1 f).1
    dsimp [Q, v]
    field_simp
  have htop : peak (fun f => D f * (Q f)⁻¹) = t := by
    apply le_antisymm
    · apply peak_le
      intro f
      rw [hr]
      exact mul_le_of_le_one_right ht.le (hz.1 f).2
    · obtain ⟨f,e⟩ := hz.2
      have h := le_peak (fun g => D g * (Q g)⁻¹) f
      simpa only [hr f, e, mul_one] using h
  refine ⟨Q, fun f => ⟨div_pos (hv f) ht, (div_le_iff₀ ht).2 ?_⟩, fun f => ?_⟩
  · change v f ≤ b * (peak v / b)
    rw [mul_comm, div_mul_cancel₀ _ hb.ne']
    exact le_peak _ _
  · rw [hr, htop]
    field_simp

end PathComparison
