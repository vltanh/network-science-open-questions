module

public import DimerLimit.Defs

public section

open Finset

namespace DimerLimit

variable {V : Type*} {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

@[simp] theorem mem_ensemble : M ∈ ensemble G ↔ M ⊆ G ∧ Matching M := by
  simp [ensemble]

@[simp] theorem mem_event {P : Edges V → Prop} :
    M ∈ event G P ↔ (M ⊆ G ∧ Matching M) ∧ P M := by
  simp [event]

theorem mass_nonneg (hb : ∀ e ∈ G, 0 ≤ b e) (h : M ⊆ G) : 0 ≤ mass b M :=
  prod_nonneg fun _ he => hb _ (h he)

theorem part_pos (hb : ∀ e ∈ G, 0 ≤ b e) : 0 < part G b := by
  have emp : Matching (∅ : Edges V) := by simp [Matching]
  exact sum_pos' (fun M h => mass_nonneg hb (mem_ensemble.mp h).1)
    ⟨∅,by simp [emp],by simp [mass]⟩

theorem prob_nonneg (hb : ∀ e ∈ G, 0 ≤ b e) (P : Edges V → Prop) :
    0 ≤ prob G b P := by
  exact div_nonneg (sum_nonneg fun M h => mass_nonneg hb (mem_event.mp h).1.1)
    (part_pos hb).le

theorem prob_le_one (hb : ∀ e ∈ G, 0 ≤ b e) (P : Edges V → Prop) :
    prob G b P ≤ 1 := by
  apply (div_le_iff₀ (part_pos hb)).mpr
  rw [one_mul]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro M h
    exact mem_ensemble.mpr (mem_event.mp h).1
  · exact fun M h _ => mass_nonneg hb (mem_ensemble.mp h).1

theorem Matching.subset (h : Matching M) (sub : N ⊆ M) : Matching N :=
  fun _ he _ hf => h _ (sub he) _ (sub hf)

theorem Pairs.subset (h : Pairs G) (sub : M ⊆ G) : Pairs M :=
  fun _ he => h _ (sub he)

variable [DecidableEq V]

@[simp] theorem mem_inside : e ∈ inside M S ↔ e ∈ M ∧ e ⊆ S := mem_filter

theorem inside_subset : inside M S ⊆ M := filter_subset _ _

theorem covered_inside : covered (inside M S) ⊆ S := by
  intro x hx
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
  exact (mem_inside.mp he).2 xe

theorem free_iff : free M u ↔ u ∉ covered M := by
  simp [free, covered]

theorem twice (h : Matching M) (g : Pairs M) : #(covered M) = 2 * #M := by
  have a : (↑M : Set (Finset V)).PairwiseDisjoint id := by
    intro e he f hf ne
    exact disjoint_left.mpr fun _ x y => ne (h _ he _ hf _ x y)
  unfold covered
  rw [card_biUnion a]
  calc
    _ = ∑ _ ∈ M, 2 := sum_congr rfl fun e he => g e he
    _ = _ := by simp [mul_comm]

theorem twice_inside (h : Matching M) (g : Pairs M) (S : Finset V) :
    #(covered (inside M S)) = 2 * #(inside M S) :=
  twice (h.subset inside_subset) (g.subset inside_subset)

theorem push_sum {A B : Type*} [DecidableEq B] {s : Finset A} {t : Finset B}
    {f : A → ℝ} {g : B → ℝ} (i : A → B)
    (into : ∀ x ∈ s, i x ∈ t) (inj : Set.InjOn i s)
    (step : ∀ x ∈ s, f x ≤ g (i x)) (pos : ∀ x ∈ t, 0 ≤ g x) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  have sub : s.image i ⊆ t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact into x hx
  have cmp := sum_le_sum_of_subset_of_nonneg sub (fun y h _ => pos y h)
  rw [sum_image inj] at cmp
  exact (sum_le_sum step).trans cmp

end DimerLimit
