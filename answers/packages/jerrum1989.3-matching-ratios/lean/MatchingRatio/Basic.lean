module

public import MatchingRatio.Defs

public section

open Finset

namespace MatchingRatio

variable {V : Type*} {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

@[simp] theorem mem_ensemble : M ∈ ensemble G ↔ M ⊆ G ∧ Matching M := by
  simp [ensemble]

@[simp] theorem mem_states {A : Finset V} :
    M ∈ states G A ↔ M ∈ ensemble G ∧ ∀ x, free M x ↔ x ∈ A := by
  simp only [states,mem_filter]

theorem mass_nonneg (hb : ∀ e ∈ G, 0 ≤ b e) (h : M ⊆ G) : 0 ≤ mass b M :=
  prod_nonneg fun _ he => hb _ (h he)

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

theorem insert_pair (m : Matching M) (a : free M u) (c : free M v) :
    Matching (insert {u,v} M) := by
  have h : ∀ f ∈ M, ∀ w ∈ ({u,v} : Finset V), w ∉ f := by
    intro f hf w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact a f hf
    · exact c f hf
  intro e he f hf w we wf
  rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hf with rfl|hf
  · rfl
  · exact (h f hf w we wf).elim
  · exact (h e he w wf we).elim
  · exact m e he f hf w we wf

theorem free_erase (m : Matching M) (he : e ∈ M) (ue : u ∈ e) : free (M.erase e) u := by
  intro f hf h
  obtain ⟨hf1,hf2⟩ := mem_erase.mp hf
  exact hf1 (m f hf2 e he u h ue)

section Budget

variable {α ι : Type*} {A : Finset α} {I : Finset ι}
    {f : α → ℝ} {P : α → Prop} {Q : ι → α → Prop}
    [DecidablePred P] [∀ i, DecidablePred (Q i)]

theorem finite_budget (p : ∀ x ∈ A, 0 ≤ f x)
    (hit : ∀ x ∈ A, ∃ i ∈ I, Q i x) :
    ∑ x ∈ A, f x ≤ ∑ i ∈ I, ∑ x ∈ A with Q i x, f x := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨i,hi,g⟩ := hit x hx
  have nonneg (j) (_ : j ∈ I) : 0 ≤ if Q j x then f x else 0 := by
    split
    · exact p x hx
    · exact le_rfl
  simpa only [ite_eq_left g] using single_le_sum nonneg hi

end Budget

end MatchingRatio
