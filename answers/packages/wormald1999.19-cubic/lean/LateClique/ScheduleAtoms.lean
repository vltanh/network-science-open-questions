module

public import LateClique.ScheduleRecursion
public import LateClique.Rising

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d j i r : ℕ} {E U : EdgeSet k} {σ : Schedule k}

lemma admissible_rank (hu : admissible U j σ) : firstRank σ ≤ j := by
  rcases σ with _|⟨⟨r,a⟩,σ⟩
  · exact Nat.zero_le _
  rw [admissible] at hu
  exact hu.1

lemma admissible_here (hn : U.Nonempty) (j : ℕ) (σ : Schedule k) :
    admissible U j σ ↔ (0 < j ∧ admissible U (j-1) σ) ∨
      ∃ p ∈ U, ∃ τ, σ = stamp j p τ ∧ admissible (U.erase p) j τ := by
  rcases σ with _|⟨⟨r,a⟩,σ⟩
  · simp [admissible,stamp,hn.ne_empty]
  simp only [admissible,stamp,List.cons.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨hr,p,hp,rfl,hh⟩
    rcases hr.eq_or_lt with h|h
    · subst r
      exact Or.inr ⟨p,hp,σ,⟨⟨rfl,rfl⟩,rfl⟩,hh⟩
    exact Or.inl ⟨by omega,by omega,p,hp,rfl,hh⟩
  rintro (⟨_,hr,hh⟩|⟨p,hp,τ,⟨⟨rfl,rfl⟩,rfl⟩,hh⟩)
  · exact ⟨by omega,hh⟩
  exact ⟨le_rfl,p,hp,rfl,hh⟩

lemma schedule_nonneg {U : EdgeSet k} (he : Target d E) (hu : U ⊆ E) (j : ℕ) {f : Schedule k → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ scheduleMean E U j f := by
  by_cases hn : U.Nonempty
  · rw [schedule_step E U j f (by have := card_pos.mpr hn; omega)]
    apply div_nonneg _ (pair_nonempty he hu hn j).le
    apply add_nonneg
    · by_cases hj : j = 0
      · simp [hj,outsidePairs]
      exact mul_nonneg (outside_nonneg j) (schedule_nonneg he hu (j-1) hf)
    apply sum_nonneg
    intro p hp
    exact schedule_nonneg he ((erase_subset p U).trans hu) j (f:=f ∘ stamp j p) (fun σ => hf _)
  rw [not_nonempty_iff_eq_empty.mp hn,schedule_empty]
  exact hf []
termination_by #U+j
decreasing_by
  · omega
  · rw [card_erase_of_mem hp]
    have := card_pos.mpr hn
    omega

lemma schedule_hit {U : EdgeSet k} (he : Target d E) (hu : U ⊆ E) (j : ℕ) {f : Schedule k → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) :
    0 < scheduleMean E U j f ↔ ∃ σ, admissible U j σ ∧ 0 < f σ := by
  by_cases hn : U.Nonempty
  · have outer :
        (0 < outsidePairs j * scheduleMean E U (j-1) f) ↔
        (0 < j ∧ ∃ σ, admissible U (j-1) σ ∧ 0 < f σ) := by
      by_cases hj : j = 0
      · simp [hj,outsidePairs]
      have h1 : 0 < j := by omega
      rw [mul_pos_iff_of_pos_left (zero_lt_one.trans_le (outside_lower h1)),
        schedule_hit he hu (j-1) hf,and_iff_right h1]
    have nneg (p : Fin k × Fin k) (_ : p ∈ U) :
        0 ≤ scheduleMean E (U.erase p) j (f ∘ stamp j p) :=
      schedule_nonneg he ((erase_subset p U).trans hu) j (f:=f ∘ stamp j p) (fun _ => hf _)
    have inside (p : Fin k × Fin k) (hp : p ∈ U) :
        0 < scheduleMean E (U.erase p) j (f ∘ stamp j p) ↔
        ∃ τ, admissible (U.erase p) j τ ∧ 0 < f (stamp j p τ) :=
      schedule_hit he ((erase_subset p U).trans hu) j (f:=f ∘ stamp j p) (fun _ => hf _)
    have plus {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
        0 < x + y ↔ 0 < x ∨ 0 < y := by constructor <;> intro <;> grind
    rw [schedule_step E U j f (by have := card_pos.mpr hn; omega),
      div_pos_iff_of_pos_right (pair_nonempty he hu hn _),
      plus (mul_nonneg (outside_nonneg _) (schedule_nonneg he hu _ hf)) (sum_nonneg nneg),
      outer,sum_pos_iff_of_nonneg nneg]
    constructor
    · rintro (⟨hj,τ,hτ,hfτ⟩|⟨p,hp,hp'⟩)
      · exact ⟨τ,(admissible_here hn j τ).mpr (Or.inl ⟨hj,hτ⟩),hfτ⟩
      obtain ⟨τ,hτ,hfτ⟩ := (inside p hp).mp hp'
      exact ⟨_,(admissible_here hn j _).mpr (Or.inr ⟨p,hp,τ,rfl,hτ⟩),hfτ⟩
    rintro ⟨τ,hτ,hfτ⟩
    rcases (admissible_here hn j τ).mp hτ with ⟨hj,hc⟩|⟨p,hp,δ,rfl,hδ⟩
    · exact Or.inl ⟨hj,τ,hc,hfτ⟩
    exact Or.inr ⟨p,hp,(inside p hp).mpr ⟨δ,hδ,hfτ⟩⟩
  rw [not_nonempty_iff_eq_empty.mp hn,schedule_empty]
  constructor
  · exact fun h => ⟨[],rfl,h⟩
  rintro ⟨(_ | ⟨⟨r,a⟩,τ⟩),hτ,hfτ⟩
  · exact hfτ
  simp [admissible] at hτ
termination_by #U+j
decreasing_by
  · omega
  · rw [card_erase_of_mem hp]
    have := card_pos.mpr hn
    omega

end LateClique
