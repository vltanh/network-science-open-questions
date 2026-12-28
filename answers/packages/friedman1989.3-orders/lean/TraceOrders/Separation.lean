module

public import TraceOrders.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceOrders

/-- Integer samples of a polynomial sum isolate any one coefficient. See `lem:separate`. -/
theorem separation (r : ℕ) (I : Finset ℕ) (i : ℕ)
    (hi : i ∈ I) (hr : ∀ j ∈ I, j ≤ r) (X : ℕ → ℕ → ℝ)
    (hX : ∀ a : ℕ, 0 < a → Tendsto
        (fun t => ∑ j ∈ I, X j t * (a : ℝ)^(r-j)) atTop (𝓝 0)) :
    Tendsto (X i) atTop (𝓝 0) := by
  induction I using Finset.strongInductionOn generalizing X with
  | _ s ih =>
    by_cases hex : ∃ j ∈ s, j ≠ i
    · obtain ⟨j, hj, hji⟩ := hex
      let Y := fun k t => ((2 : ℝ)^(r-k) - 2^(r-j)) * X k t
      have he : ∀ a : ℕ, 0 < a → Tendsto
          (fun t => ∑ k ∈ s.erase j, Y k t * (a : ℝ)^(r-k)) atTop (𝓝 0) := by
        intro a ha
        have hh := (hX (2*a) (by omega)).sub ((hX a ha).const_mul ((2:ℝ)^(r-j)))
        rw [mul_zero, sub_zero] at hh
        refine hh.congr fun t => ?_
        have hh' := sum_erase_add s (fun k => Y k t * (a : ℝ)^(r-k)) hj
        change ∑ k ∈ s.erase j, Y k t * (a : ℝ)^(r-k) + _ = _ at hh'
        rw [show Y j t = 0 by simp [Y], zero_mul, add_zero] at hh'
        rw [hh', mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
        unfold Y
        ring
      have ht := ih (s.erase j) (erase_ssubset hj) (mem_erase.mpr ⟨Ne.symm hji, hi⟩)
        (fun k hk => hr k (mem_of_mem_erase hk)) Y he
      have hn : (2 : ℝ)^(r-i) - 2^(r-j) ≠ 0 := by
        intro heq
        have he' : r-i = r-j := pow_right_injective₀
          (by norm_num : (0 : ℝ) < 2) (by norm_num) (sub_eq_zero.mp heq)
        have := hr i hi
        have := hr j hj
        omega
      have hh := ht.div_const ((2 : ℝ)^(r-i) - 2^(r-j))
      rw [zero_div] at hh
      exact hh.congr fun t => mul_div_cancel_left₀ _ hn
    · have hs : s = {i} := by
        ext x
        rw [mem_singleton]
        exact ⟨fun hx => Classical.byContradiction fun hn => hex ⟨x,hx,hn⟩, fun hx => hx.symm ▸ hi⟩
      simpa [hs] using hX 1 (by decide)

end TraceOrders
