module

public import PottsCover.Sharp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PottsCover

variable {V : Type}

variable {n : ℕ}

lemma star_cases {D : Finset (StarVertex n)} (hd : D ∈ starParts n) :
    D = spine n ∨ ∃ t, D = {.inr t} := by
  simpa [starParts, leaves, eq_comm] using hd

lemma star_partition (n : ℕ) : IsPartition (starParts n) := by
  constructor
  · rintro (a|t)
    · refine ⟨spine n, ⟨mem_insert_self _ _, ?_⟩, ?_⟩
      · cases a <;> simp [spine]
      · rintro D ⟨hd,hv⟩
        rcases star_cases hd with he | ⟨u,rfl⟩
        · exact he
        · simp at hv
    · refine ⟨{.inr t}, ⟨?_,mem_singleton_self _⟩, ?_⟩
      · apply mem_insert_of_mem
        exact mem_image.mpr ⟨t, mem_univ t, rfl⟩
      · rintro D ⟨hd,hv⟩
        rcases star_cases hd with rfl | ⟨u,rfl⟩
        · simp [spine] at hv
        · rw [mem_singleton.mp hv]
  · intro D hd
    rcases star_cases hd with rfl | ⟨u,rfl⟩ <;> simp [spine]

lemma spine_cases {S : Finset (StarVertex n)} (hs : S ⊆ spine n) :
    S = ∅ ∨ S = {.inl false} ∨ S = {.inl true} ∨ S = spine n := by
  by_cases h : Sum.inl false ∈ S
  · by_cases h' : Sum.inl true ∈ S
    · right; right; right
      exact Subset.antisymm hs (insert_subset_iff.mpr ⟨h, singleton_subset_iff.mpr h'⟩)
    · right; left
      exact eq_singleton_iff_unique_mem.mpr ⟨h, fun x hx =>
        (mem_insert.mp (hs hx)).resolve_right (fun he => h' (mem_singleton.mp he ▸ hx))⟩
  · have : S ⊆ {Sum.inl true} := fun x hx =>
      (mem_insert.mp (hs hx)).resolve_left (fun he => h (he ▸ hx))
    rcases subset_singleton_iff.mp this with he|he
    · exact Or.inl he
    · exact Or.inr (Or.inr (Or.inl he))

lemma destination {D : Finset V} {P : Finset (Finset V)}
    (hd : D ∈ insert ∅ P) : D = ∅ ∨ D ∈ P :=
  mem_insert.mp hd

lemma star_stable (n : ℕ) (g : ℝ) (hg : 1/2 ≤ g) (hlt : g < 1) :
    SubsetOptimal (doubleStar n) g (starParts n) := by
  intro C hc D hd hn S hs
  rw [offer_split (doubleStar n) g hs]
  have hh : D = ∅ ∨ D = spine n ∨ ∃ t, D = {.inr t} :=
    (destination hd).imp_right star_cases
  rcases star_cases hc with rfl | ⟨⟨a,i⟩,rfl⟩
  · rcases hh with rfl | rfl | ⟨⟨b,j⟩,rfl⟩
    · rcases spine_cases hs with rfl | rfl | rfl | rfl
      all_goals
        simp only [offer, arcs, deg, score, slack, spine, sum_empty, sum_singleton,
          sum_insert, mem_singleton, Sum.inl.injEq, Bool.false_eq_true, not_false_eq_true]
        norm_num [edge, doubleStar, starAdj, spine]
      all_goals linarith
    · exact (hn rfl).elim
    · cases b <;> rcases spine_cases hs with rfl | rfl | rfl | rfl
      all_goals
        simp only [offer, arcs, deg, score, slack, spine, sum_empty, sum_singleton,
          sum_insert, mem_singleton, Sum.inl.injEq, Bool.false_eq_true, not_false_eq_true]
        norm_num [edge, doubleStar, starAdj, spine]
      all_goals linarith
  · rcases hh with rfl | rfl | ⟨⟨b,j⟩,rfl⟩
    all_goals cases a <;> rcases subset_singleton_iff.mp hs with rfl | rfl
    all_goals
      simp only [offer, arcs, deg, score, slack, spine, sum_empty, sum_singleton,
        sum_insert, mem_singleton, Sum.inl.injEq, Bool.false_eq_true, not_false_eq_true]
      norm_num [edge, doubleStar, starAdj, spine]
    all_goals linarith

lemma center_deg (n : ℕ) (a : Bool) :
    deg (doubleStar n) univ (.inl a) = (n:ℝ)+1 := by
  simp only [deg, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> simp [edge, doubleStar, starAdj, add_comm]

lemma end_deg (n : ℕ) (t : Bool × Fin n) :
    deg (doubleStar n) univ (.inr t) = 1 := by
  obtain ⟨a,i⟩ := t
  cases a <;> simp [deg, Fintype.sum_sum_type, edge, doubleStar, starAdj]

/-- The edge count bound is attained at each positive integral degree cap. See `thm:stars`. -/
theorem exactFloor (n : ℕ) (g : ℝ) (hg : 1/2 ≤ g) (hlt : g < 1) :
    IsPartition (starParts n) ∧ SubsetOptimal (doubleStar n) g (starParts n) ∧
    (∀ v, deg (doubleStar n) univ v ≤ (n:ℝ)+1) ∧
    deg (doubleStar n) univ (.inl true) = (n:ℝ)+1 ∧
    arcs (doubleStar n) univ univ / 2 = 2*(n:ℝ)+1 ∧
    quality (doubleStar n) g (starParts n) = 1-g := by
  refine ⟨star_partition n, star_stable n g hg hlt, ?_, center_deg n true, ?_, ?_⟩
  · rintro (a|t)
    · exact (center_deg n a).le
    · rw [end_deg]
      simp
  · simp only [arcs, Fintype.sum_sum_type, center_deg, end_deg, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  · have h : spine n ∉ leaves n := by
      intro hh
      obtain ⟨u,_,hu⟩ := mem_image.mp hh
      have hm : Sum.inl false ∈ spine n := mem_insert_self _ _
      rw [← hu] at hm
      simp at hm
    have he : score (doubleStar n) g (spine n) = 1 - g := by
      simp only [spine, score, arcs, deg, sum_insert, mem_singleton, Sum.inl.injEq,
        Bool.false_eq_true, not_false_eq_true, sum_singleton]
      norm_num [edge, doubleStar, starAdj]
    have h0 : (∑ C ∈ leaves n, score (doubleStar n) g C) = 0 := by
      refine sum_eq_zero fun C hc => ?_
      obtain ⟨u,_,rfl⟩ := mem_image.mp hc
      exact score_single _ _ _
    rw [quality, starParts, sum_insert h, he, h0, add_zero]

end PottsCover
