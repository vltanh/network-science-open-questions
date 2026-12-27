module

public import TreeCounts.Split

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {h : V} {r : ℕ}

theorem superincreasing (hn : ¬Split d h r) :
    ∃ f : V, ∀ i, i ≠ h → i ≠ f → 2*d i ≤ r →
      ∀ S : Finset V, h ∉ S → i ∉ S → f ∉ S → (∀ j ∈ S, d j ≤ d i) →
      (∑ j ∈ S, d j) < d i := by
  let O := univ.filter fun j => j ≠ h ∧ ¬Even (d j)
  have hm : ∃ f : V, ∀ j ∈ O, f ∈ O ∧ d f ≤ d j := by
    by_cases ho : O.Nonempty
    · obtain ⟨f,hf,hl⟩ := exists_min_image O d ho
      exact ⟨f,fun j hj => ⟨hf,hl j hj⟩⟩
    exact ⟨h,fun j hj => False.elim (ho ⟨j,hj⟩)⟩
  obtain ⟨f,hf⟩ := hm
  refine ⟨f,?_⟩
  intro i hh hi hu S hs ht hv hd
  by_cases he : Even (d i + ∑ j ∈ S, d j)
  · exact parity_guard hn hh hu hs ht hd he
  have hex : ∃ j ∈ O, d j ≤ d i := by
    by_contra! hb
    apply he
    rw [Nat.even_add]
    have eo (j : V) (h1 : j ≠ h) (h2 : d j ≤ d i) : Even (d j) := by
      by_contra hj
      exact (hb j (mem_filter.mpr ⟨mem_univ _,h1,hj⟩)).not_ge h2
    exact iff_of_true (eo i hh le_rfl)
      (even_sum d fun j hj => eo j (ne_of_mem_of_not_mem hj hs) (hd j hj))
  obtain ⟨j,hj,hl⟩ := hex
  obtain ⟨hf,hfj⟩ := hf j hj
  obtain ⟨hf1,hf2⟩ := (mem_filter.mp hf).2
  have hp : Even (d i + ∑ j ∈ insert f S, d j) := by
    rw [sum_insert hv,add_left_comm,Nat.even_add]
    exact iff_of_false hf2 he
  have hb := parity_guard hn hh hu (by simp [Ne.symm hf1,hs] : h ∉ insert f S)
    (by simp [hi,ht]) (by
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hfj.trans hl
      exact hd j hj) hp
  rw [sum_insert hv] at hb
  omega

omit [Fintype V] [DecidableEq V] in
theorem large_card {S : Finset V} (ht : (∑ j ∈ S, d j) ≤ 2*r)
    (hl : ∀ j ∈ S, r < 2*d j) : S.card ≤ 3 := by
  by_contra! hc
  have hs := sum_le_sum (s := S) (f := fun _ => r+1) (g := fun j => 2*d j) hl
  rw [sum_const,smul_eq_mul,← mul_sum] at hs
  have hu := Nat.mul_le_mul_right (r+1) hc
  nlinarith

end TreeCounts
