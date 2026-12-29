module

public import Band.Chain

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Band

variable {V : Type} [Fintype V]

private theorem key_lt (b : V → ℕ) {x y : V} (h : b x < b y) :
    key b x < key b y := by
  unfold key
  have h₁ := Nat.mul_le_mul_left (Fintype.card V) (show b x + 1 ≤ b y from h)
  rw [Nat.mul_add, Nat.mul_one] at h₁
  have h₂ := (Fintype.equivFin V x).isLt
  omega

private theorem rank_lt (b : V → ℕ) {x y : V} (h : key b x < key b y) :
    rank b x < rank b y := by
  apply card_lt_card
  apply (ssubset_iff_of_subset _).mpr
  · exact ⟨x, by simp [h], by simp⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ i, lt_trans (mem_filter.mp hi).2 h⟩

private theorem rank_eq (b : V → ℕ) (x : V) :
    (rank b x:ℝ) = ∑ i, if key b i < key b x then (1:ℝ) else 0 := by
  rw [sum_boole]; rfl

/-- Sorting by bin with distinct tie indices bounds the span by the intervening loads. See `lem:order`. -/
theorem ordering {V : Type} [Fintype V] (bin : V → ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hb : ∀ x, load bin (bin x) ≤ a) : Layout bin a := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    have e : key bin x = key bin y := by
      rcases lt_trichotomy (key bin x) (key bin y) with hl|he|hg
      · exact False.elim ((rank_lt _ hl).ne h)
      · exact he
      · exact False.elim ((rank_lt _ hg).ne h.symm)
    have eq : bin x = bin y := by
      rcases lt_trichotomy (bin x) (bin y) with hl|he|hg
      · exact False.elim ((key_lt _ hl).ne e)
      · exact he
      · exact False.elim ((key_lt _ hg).ne e.symm)
    unfold key at e
    rw [eq] at e
    exact (Fintype.equivFin V).injective (Fin.ext (Nat.add_left_cancel e))
  · intro x
    rw [← card_univ]
    exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨x, mem_univ _, by simp⟩)
  · intro x y h
    have hl : ∀ i, load bin i ≤ a := by
      intro i
      by_cases he : ∃ t, i = bin t
      · obtain ⟨t,rfl⟩ := he; exact hb t
      · push Not at he
        simpa [load, hit, he] using ha
    let s := Icc (bin x) (bin y)
    calc
      _ ≤ (rank bin x:ℝ) + ∑ j ∈ s, load bin j := by
        rw [rank_eq, rank_eq]
        unfold load
        rw [sum_comm (s := s), ← sum_add_distrib]
        apply sum_le_sum
        intro i _
        unfold hit
        rw [sum_ite_eq']
        simp only [s, mem_Icc]
        by_cases h₁ : key bin i < key bin x
        · rw [ite_eq_left h₁]; split <;> split <;> norm_num
        · rw [ite_eq_right h₁]
          by_cases h₂ : key bin i < key bin y
          · have h₃ : bin x ≤ bin i := le_of_not_gt (fun l => h₁ (key_lt _ l))
            have h₄ : bin i ≤ bin y := le_of_not_gt (fun l => h₂.not_ge (key_lt _ l).le)
            simp [h₂,h₃,h₄]
          · simp only [ite_eq_right h₂]; split <;> norm_num
      _ ≤ (rank bin x:ℝ) + ∑ _j ∈ s, a :=
        add_le_add le_rfl (sum_le_sum fun i _ => hl i)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, show s.card = bin y + 1 - bin x from Nat.card_Icc _ _, show bin y + 1 - bin x =
          bin y - bin x + 1 by omega, Nat.cast_add, Nat.cast_one]

end Band
