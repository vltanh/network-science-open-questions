module

public import RangeTail.Thin

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V]

/-- An excessive weighted discrepancy has a witness using few prediction factors. See `lem:test`. -/
theorem sparse_test {V : Type} [Fintype V] (p : V → ℕ → ℝ) (M : V → ℝ)
    (m : ℕ) (a b c r K : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a * b < 1)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hM : ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) → score M w ≤ K)
    (h : r + c * (a * b) * m < score M (fun v => weight (p v) a m)) :
    ∃ u ⊆ range m, (u.card : ℝ) ≤ K / c ∧ r < score M (test p b u) := by
  let f (i : ℕ) (v : V) := 1 - p v i / b
  obtain ⟨u,hu,hf⟩ := thinning f M (range m) (a*b) c (mul_nonneg ha hb.le) hab.le
  have he : mixed (a*b) f (range m) = fun v => weight (p v) a m := by
    funext v
    apply prod_congr rfl
    intro i _
    dsimp [f]
    field_simp
    ring
  rw [he, card_range] at hf
  change _ ≤ score M (test p b u) - c * u.card at hf
  have hx (v) (i) (hi : i ∈ u) : 0 ≤ 1 - p v i / b ∧ 1 - p v i / b ≤ 1 := by
    obtain ⟨h1,h2⟩ := hp v i (mem_range.mp (hu hi))
    exact ⟨sub_nonneg.mpr ((div_le_one hb).mpr h2), sub_le_self _ (div_nonneg h1 hb.le)⟩
  have hw (v : V) : 0 ≤ test p b u v ∧ test p b u v ≤ 1 := by
    refine ⟨prod_nonneg fun i hi => (hx v i hi).1, ?_⟩
    simpa [test] using (prod_le_prod₀ (s := u) (f := fun i => 1 - p v i / b)
      (g := fun _ => 1) (fun i hi => (hx v i hi).1) (fun i hi => (hx v i hi).2))
  refine ⟨u,hu, (le_div_iff₀ hc).mpr ?_, ?_⟩
  · linarith only [hr, h, hf, hM _ hw]
  · linarith only [h, hf, show 0 ≤ c * u.card by positivity]

end RangeTail
