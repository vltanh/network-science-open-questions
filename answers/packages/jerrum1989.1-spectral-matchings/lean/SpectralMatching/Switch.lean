module

public import SpectralMatching.SwitchWalk

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {F G : Finset V} {x z : V}

namespace Switching

/-- The start is free. F forbids visits, and G prescribes the other fixed points. -/
noncomputable def openSum (P : V → V → ℝ) (n : ℕ) (F G : Finset V) (x z : V) :=
  ∑ σ ∈ matchings (insert x G), matchingWeight P σ * bridge P σ n F x z

/-- The walk starts at the partner of x in a matching with fixed set G. -/
noncomputable def pairedSum (P : V → V → ℝ) (n : ℕ) (F G : Finset V) (x z : V) :=
  ∑ σ ∈ matchings G, matchingWeight P σ * bridge P σ n F (σ x) z

theorem open_blocked (n : ℕ) (hx : x ∈ F) : openSum P n F G x z = 0 := by
  exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (blocked _ hx)

theorem paired_blocked (n : ℕ) (hx : x ∈ F) (hg : x ∈ G) : pairedSum P n F G x z = 0 := by
  refine sum_eq_zero ?_
  intro σ hσ
  have h := ((mem_matchings.mp hσ).2 x).mpr hg
  rw [h, blocked _ hx, mul_zero]

theorem open_step (n : ℕ) (hx : x ∉ F) :
    openSum P (n+1) F G x z =
      ∑ y, P x y * pairedSum P n (insert x F) (insert x G) y z := by
  unfold openSum pairedSum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro σ hσ
  obtain ⟨hi, hf⟩ := mem_matchings.mp hσ
  rw [from_fixed hi ((hf x).mpr (mem_insert_self _ _)) hx, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Sum over the old partner, then free the pair. A fixed target cannot be the old
partner and contributes no return of positive length. -/
theorem paired_step (sym : ∀ a b, P a b = P b a) (n : ℕ)
    (hx : x ∉ G) (hg : ∀ v ∈ G, v ∉ F → v = z ∧ n ≠ 0) :
    pairedSum P n F G x z =
      ∑ y, P x y * openSum P n (insert x F) (insert x G) y z := by
  unfold pairedSum openSum
  rw [← sum_fiberwise_of_maps_to (s := matchings G) (t := univ)
    (g := fun σ => σ x) (fun _ _ => mem_univ _)]
  refine sum_congr rfl ?_
  intro y _
  by_cases hy : y ∈ insert x G
  · have left : ∑ σ ∈ matchings G with σ x = y,
        matchingWeight P σ * bridge P σ n F (σ x) z = 0 := by
      refine sum_eq_zero ?_
      intro σ hσ
      obtain ⟨hs, e⟩ := mem_filter.mp hσ
      exact (partner hs hx (e.symm ▸ hy)).elim
    have tail (τ : V → V) : bridge P τ n (insert x F) y z = 0 := by
      by_cases hb : y ∈ insert x F
      · exact blocked _ hb
      simp only [mem_insert, not_or] at hb
      obtain ⟨rfl, hn⟩ := hg y ((mem_insert.mp hy).resolve_left hb.1) hb.2
      cases n with
      | zero => exact (hn rfl).elim
      | succ k => exact no_return k
    rw [left]
    simp [tail]
  · refine split_pair sym hx hy _ _ ?_
    intro σ hσ e
    have hxy : y ≠ x := fun he => hy (mem_insert.mpr (.inl he))
    rw [e]
    exact detach (mem_matchings.mp hσ).1 hxy e n

theorem paired_same (n : ℕ) : pairedSum P n F (insert z F) z z = openSum P n F F z z := by
  refine sum_congr rfl ?_
  intro σ hσ
  rw [((mem_matchings.mp hσ).2 z).mpr (mem_insert_self _ _)]

theorem side_zero : pairedSum P 0 F (insert z F) x z = openSum P 0 F F x z := by
  by_cases hx : x = z
  · subst x
    exact paired_same _
  have left : pairedSum P 0 F (insert z F) x z = 0 := by
    refine sum_eq_zero ?_
    intro σ hσ
    obtain ⟨hi, hf⟩ := mem_matchings.mp hσ
    have hz : σ z = z := (hf z).mpr (mem_insert_self _ _)
    have h : σ x ≠ z := fun he => hx (hi.injective (he.trans hz.symm))
    simp [bridge, h]
  rw [left]
  simp [openSum, bridge, hx]

/-- Transfer the unmatched endpoint across the first edge of the alternating path. -/
theorem side_succ (sym : ∀ a b, P a b = P b a) (n : ℕ)
    (ih : ∀ H u v, openSum P (n+1) H (insert v H) u v = pairedSum P n H H u v) :
    pairedSum P (n+1) F (insert z F) x z = openSum P (n+1) F F x z := by
  by_cases hx : x ∈ F
  · rw [paired_blocked _ hx (mem_insert_of_mem hx), open_blocked _ hx]
  by_cases h : x = z
  · subst x
    exact paired_same _
  have hg : x ∉ insert z F := by simp [hx, h]
  have hf : ∀ v ∈ insert z F, v ∉ F → v = z ∧ n+1 ≠ 0 :=
    fun _ hv hn => ⟨(mem_insert.mp hv).resolve_right hn, Nat.succ_ne_zero n⟩
  rw [paired_step sym _ hg hf, open_step _ hx]
  simp_rw [insert_comm x z F, ih]

theorem transfer (sym : ∀ a b, P a b = P b a) (n : ℕ)
    (F : Finset V) (x z : V) :
    openSum P (n+1) F (insert z F) x z = pairedSum P n F F x z := by
  have finish (m : ℕ)
      (h : ∀ H u v, pairedSum P m H (insert v H) u v = openSum P m H H u v)
      (H : Finset V) (u v : V) :
      openSum P (m+1) H (insert v H) u v = pairedSum P m H H u v := by
    by_cases hu : u ∈ H
    · rw [open_blocked _ hu, paired_blocked _ hu hu]
    rw [open_step _ hu, paired_step sym m hu (fun _ ha hb => (hb ha).elim)]
    simp_rw [insert_comm u v H, h]
  induction n generalizing F x z with
  | zero => exact finish 0 (fun _ _ _ => side_zero) F x z
  | succ n ih => exact finish (n+1) (fun _ _ _ => side_succ sym n ih) F x z

end Switching

/-- Weighted switching for arbitrary deleted vertices. The length on the right counts
the former matching edges of the alternating path. -/
theorem switch_identity (sym : ∀ a b, P a b = P b a)
    (n : ℕ) (F : Finset V) (x z : V) :
    ∑ π ∈ matchings (insert x (insert z F)),
        matchingWeight P π * bridge P π (n+1) F x z =
      ∑ σ ∈ matchings F, matchingWeight P σ * bridge P σ n F (σ x) z :=
  Switching.transfer sym n F x z

end SpectralMatching
