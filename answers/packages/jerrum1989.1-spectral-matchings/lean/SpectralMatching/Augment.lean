module

public import SpectralMatching.Switch

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {π : V → V} {F : Finset V} {x z : V} {n : ℕ}

namespace Switching

theorem some_positive {α : Type} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (h : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, 0 < f a :=
  (sum_pos_iff_of_nonneg hf).mp h

/-- Stop a positive walk at its first visit to the target set. -/
theorem first_hit (hp : ∀ a b, 0 ≤ P a b) (T : Finset V) (hz : z ∈ T)
    (h : 0 < bridge P π n F x z) :
    ∃ y ∈ T, ∃ m ≤ n, 0 < bridge P π m (F ∪ T.erase y) x y := by
  induction n generalizing F x with
  | zero =>
    rw [bridge] at h
    split at h
    next e =>
      obtain ⟨hx, rfl⟩ := e
      exact ⟨x, hz, 0, le_rfl, by simp [bridge, hx]⟩
    next => exact (lt_irrefl _ h).elim
  | succ n ih =>
    have hx : x ∉ F := fun e => (blocked _ e).not_gt h
    by_cases ht : x ∈ T
    · exact ⟨x, ht, 0, Nat.zero_le _, by simp [bridge, hx]⟩
    rw [bridge, ite_eq_right hx] at h
    obtain ⟨w, hw, hwpos⟩ := some_positive
      (fun w _ => mul_nonneg (hp x (π w)) (walk_nonneg hp π n _ w z)) h
    have hedge := pos_of_mul_pos_left hwpos (walk_nonneg hp _ _ _ _ _)
    obtain ⟨y, hy, m, hm, hmpos⟩ := ih (pos_of_mul_pos_right hwpos (hp _ _))
    refine ⟨y, hy, m+1, Nat.succ_le_succ hm, ?_⟩
    have hfree : x ∉ F ∪ T.erase y := by simp [hx, ht]
    rw [bridge, ite_eq_right hfree]
    rw [insert_union, insert_union] at hmpos
    exact sum_pos' (fun _ _ => mul_nonneg (hp _ _) (walk_nonneg hp _ _ _ _ _))
      ⟨w, hw, mul_pos hedge hmpos⟩

theorem shorten (sym : ∀ a b, P a b = P b a) (hp : ∀ a b, 0 ≤ P a b)
    (hπ : π ∈ matchings F) (hw : 0 < matchingWeight P π)
    (hx : x ∈ F) (hz : z ∈ F.erase x) (h : 0 < bridge P π n ∅ x z) :
    ∃ y ∈ F.erase x, ∃ σ ∈ matchings ((F.erase x).erase y), 0 < matchingWeight P σ := by
  obtain ⟨y, hy, m, _, hb⟩ := first_hit hp (F.erase x) hz h
  have nyx := (mem_erase.mp hy).1
  rw [empty_union] at hb
  cases m with
  | zero => simp [bridge, nyx.symm] at hb
  | succ k =>
    let H := (F.erase x).erase y
    have hπ' : π ∈ matchings (insert x (insert y H)) := by
      unfold H
      rwa [insert_erase hy, insert_erase hx]
    have pos : 0 < ∑ τ ∈ matchings (insert x (insert y H)),
        matchingWeight P τ * bridge P τ (k+1) H x y :=
      sum_pos' (fun _ _ => mul_nonneg (matchingWeight_nonneg hp _) (walk_nonneg hp _ _ _ _ _))
        ⟨π, hπ', mul_pos hw hb⟩
    rw [switch_identity sym] at pos
    obtain ⟨σ, hσ, hpσ⟩ := some_positive
      (fun σ _ => mul_nonneg (matchingWeight_nonneg hp σ) (walk_nonneg hp σ k H (σ x) y)) pos
    exact ⟨y, hy, σ, hσ, pos_of_mul_pos_left hpσ (walk_nonneg hp _ _ _ _ _)⟩

theorem augment_induction (sym : ∀ a b, P a b = P b a) (hp : ∀ a b, 0 ≤ P a b)
    (walk : ∀ σ : V → V, Function.Involutive σ → ∀ x z, x ≠ z → σ x = x → σ z = z →
      ∃ k, 0 < bridge P σ k ∅ x z)
    (F : Finset V) (even : Even F.card) (pos : ∃ π ∈ matchings F, 0 < matchingWeight P π) :
    ∃ σ ∈ matchings (∅ : Finset V), 0 < matchingWeight P σ := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases he : F = ∅
    · rwa [he] at pos
    have hn := ne_empty_iff_nonempty.mp he
    have hc : 0 < F.card := card_pos.mpr hn
    have heven := Nat.even_iff.mp even
    obtain ⟨x, hx⟩ := hn
    obtain ⟨z, hz, hzx⟩ := exists_mem_ne (show 1 < F.card by omega) x
    obtain ⟨π, hπ, hw⟩ := pos
    obtain ⟨hi, hf⟩ := mem_matchings.mp hπ
    obtain ⟨_, hb⟩ := walk π hi x z hzx.symm ((hf x).mpr hx) ((hf z).mpr hz)
    obtain ⟨y, hy, hs⟩ := shorten sym hp hπ hw hx (mem_erase.mpr ⟨hzx, hz⟩) hb
    refine ih _ (Finset.ssubset_of_ssubset_of_subset (erase_ssubset hy) (erase_subset _ _)) ?_ hs
    rw [card_erase_of_mem hy, card_erase_of_mem hx, Nat.even_iff]
    omega

theorem edge_pos (sym : ∀ a b, P a b = P b a) (hp : ∀ a b, 0 ≤ P a b)
    (hπ : π ∈ matchings ∅) (hw : 0 < matchingWeight P π) (v : V) : 0 < P v (π v) := by
  let r := Fintype.equivFin V
  obtain ⟨hi, hf⟩ := mem_matchings.mp hπ
  have ne : v ≠ π v := fun e => notMem_empty _ ((hf v).mp e.symm)
  have forward (u : V) (hu : r u < r (π u)) : 0 < P u (π u) := by
    apply lt_of_le_of_ne (hp _ _)
    intro he
    have hz : matchingWeight P π = 0 := by
      unfold matchingWeight
      apply prod_eq_zero (mem_univ u)
      simp [show Fintype.equivFin V u < Fintype.equivFin V (π u) from hu, he.symm]
    exact hw.ne' hz
  rcases lt_or_gt_of_ne (r.injective.ne ne) with h|h
  · exact forward v h
  · have hh := forward (π v) (by rwa [hi v])
    rwa [hi v, sym (π v) v] at hh

end Switching

/-- The support has a perfect matching whenever a positive walk can join any two
distinct fixed points of an involution. -/
theorem positive_perfect (even : Even (Fintype.card V)) (sym : ∀ a b, P a b = P b a)
    (hp : ∀ a b, 0 ≤ P a b)
    (walk : ∀ σ : V → V, Function.Involutive σ → ∀ x z, x ≠ z → σ x = x → σ z = z →
      ∃ k, 0 < bridge P σ k ∅ x z) :
    ∃ σ ∈ matchings (∅ : Finset V), 0 < matchingWeight P σ ∧ ∀ v, 0 < P v (σ v) := by
  have h : id ∈ matchings (univ : Finset V) := mem_matchings.mpr ⟨fun _ => rfl, by simp⟩
  have hpos : 0 < matchingWeight P id := by simp [matchingWeight]
  obtain ⟨σ, hσ, hw⟩ := Switching.augment_induction sym hp walk univ
    (by rwa [card_univ]) ⟨id, h, hpos⟩
  exact ⟨σ, hσ, hw, Switching.edge_pos sym hp hσ hw⟩

theorem partition_pos (even : Even (Fintype.card V)) (sym : ∀ a b, P a b = P b a)
    (hp : ∀ a b, 0 ≤ P a b)
    (walk : ∀ σ : V → V, Function.Involutive σ → ∀ x z, x ≠ z → σ x ≠ z →
      0 < bridge P σ n ∅ x z) :
    0 < partition P ∅ := by
  obtain ⟨σ, hσ, hw, _⟩ := positive_perfect even sym hp
    (fun τ hi u v huv hu _ => ⟨n, walk τ hi u v huv (by rwa [hu])⟩)
  exact sum_pos' (fun _ _ => matchingWeight_nonneg hp _) ⟨σ, hσ, hw⟩

end SpectralMatching
