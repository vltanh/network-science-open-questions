module

public import KernelParity.Bijection

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace KernelParity


variable {r : ℕ}

lemma partition (hr : 0 < r) (n : ℕ) :
    (∑ G ∈ kernels r n, weight G) =
      (∑ G ∈ highSet r n, weight G) + ∑ G ∈ lowSet r n, weight G := by
  have eq : lowSet r n = (kernels r n).filter (fun G => ¬High G) := by
    refine filter_congr fun G hg => ?_
    obtain ⟨ht,hn⟩ := dichotomy hr (mem_kernels.mp hg)
    exact ⟨fun hl hh => hn ⟨hh,hl⟩,fun hh => ht.resolve_left hh⟩
  rw [eq]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- The normalized mass is the sum of consecutive high masses. See `thm:recurrence`. -/
theorem recurrence {r : ℕ} (hr : 0 < r) (n : ℕ) :
    mass r (n+1) = highMass r (n+1) + highMass r n := by
  unfold mass highMass
  rw [partition hr,transfer,add_div,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hn

lemma mass_zero (hr : 0 < r) : mass r 0 = 0 := by
  have he : kernels r 0 = ∅ := by
    ext G
    rw [mem_kernels]
    exact iff_of_false (fun h => hr.ne (by simpa [arcs] using h.2.2)) (notMem_empty _)
  simp [mass,he]

lemma high_zero (r : ℕ) : highMass r 0 = 0 := by
  have he : highSet r 0 = ∅ := by
    ext G
    rw [mem_high]
    exact iff_of_false (fun h => Fin.elim0 (Classical.choose h.2)) (notMem_empty _)
  simp [highMass,he]

lemma high_top (r : ℕ) : highMass r (2*r) = 0 := by
  have he : highSet r (2*r) = ∅ := by
    ext G
    rw [mem_high]
    exact iff_of_false (fun h => (lt_irrefl _ ((bound h.1).2 h.2))) (notMem_empty _)
  simp [highMass,he]

/-- The reduced polynomial factors by one plus the vertex variable. See `thm:factor`. -/
theorem factor {r : ℕ} (hr : 0 < r) (u : ℚ) :
    (∑ n ∈ range (2*r+1), mass r n * u^n) =
      (1+u) * ∑ n ∈ range (2*r), highMass r n * u^n := by
  let g := fun i => highMass r i * u^i
  have hs : (∑ i ∈ range (2*r), g (i+1)) = ∑ i ∈ range (2*r), g i := by
    have h := sum_range_succ' g (2*r)
    rw [sum_range_succ] at h
    simpa [g,high_zero,high_top] using h.symm
  rw [sum_range_succ',mass_zero hr,zero_mul,add_zero]
  have he : ∀ i : ℕ, mass r (i+1) * u^(i+1) = g (i+1) + u * g i := by
    intro i
    rw [recurrence hr]
    unfold g
    rw [pow_succ]
    ring
  simp_rw [he]
  rw [sum_add_distrib,hs,← mul_sum]
  change _ = (1+u) * ∑ i ∈ range (2*r), g i
  ring

/-- At every positive excess the even and odd weighted totals agree. See `cor:parity`. -/
theorem parity {r : ℕ} (hr : 0 < r) :
    (∑ n ∈ range (2*r+1), (-1 : ℚ)^n * mass r n) = 0 := by
  simpa only [mul_comm ((-1 : ℚ)^_),add_neg_cancel,zero_mul] using factor hr (-1)

end KernelParity
