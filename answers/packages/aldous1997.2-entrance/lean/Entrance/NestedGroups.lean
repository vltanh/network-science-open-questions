module

public import Entrance.NestedFibers

@[expose] public section

namespace Entrance.Forward.Nested

open Finset MeasureTheory ProbabilityTheory Filter Topology
open Entrance.Avoidance Entrance.Fluctuation
open scoped Classical

noncomputable section

variable {m n k : ℕ} {x : Row n} {s : Row m}

def group (x : Row n) (π : Fin n → Fin k) (j : Fin k) :=
  ∑ i with π i = j, x i

def markedGroups (π : Fin n → Fin k) (s : Row m) (a : Row n) (j : Fin m) :=
  (marked a (s j)).image π

def markedSets (s : Row m) (a : Row k) (j : Fin m) := marked a (s j)

lemma group_pos (hx : ∀ i, 0 < x i) {π : Fin n → Fin k} (hπ : Function.Surjective π)
    (j : Fin k) : 0 < group x π j := by
  obtain ⟨i,hi⟩ := hπ j
  exact sum_pos (fun i _ => hx i) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

lemma group_sum (x : Row n) (π : Fin n → Fin k) (D : Part k) (u : Row k) :
    (∑ j ∈ D, group x π j*u j) = ∑ i with π i ∈ D, x i*u (π i) := by
  have hm : ∀ i ∈ univ.filter (fun i => π i ∈ D), π i ∈ D := fun _ hi => (mem_filter.mp hi).2
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j hj => ?_
  rw [group,sum_mul,filter_filter]
  have he : (univ.filter (fun i => π i ∈ D ∧ π i = j)) =
      univ.filter (fun i => π i = j) := by
    apply filter_congr
    exact fun _ _ => and_iff_right_of_imp fun h => h.symm ▸ hj
  rw [he]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma group_mass (x : Row n) (π : Fin n → Fin k) (D : Part k) :
    (∑ j ∈ D, group x π j) = ∑ i with π i ∈ D, x i := by
  simpa only [mul_one] using group_sum x π D (fun _ => 1)

/-- Each simultaneous upper test on the family of marked groups imposes
only its latest forbidden time on each group. -/
lemma choose_thresholds (hs : ∀ l, 0 < s l) (T : Fin m → Part k) :
    ∃ D : Part k, ∃ u : Row k, (∀ j ∈ D, 0 ≤ u j) ∧
      ∀ j t, (∀ l, t ≤ s l → j ∈ T l) ↔ (j ∈ D → u j < t) := by
  let L := fun j => univ.filter (fun l => j ∉ T l)
  let D := univ.filter fun j => (L j).Nonempty
  have hmax (j : Fin k) : ∃ r : ℝ, (j ∈ D → 0 ≤ r) ∧
      ∀ t, (∀ l, t ≤ s l → j ∈ T l) ↔ (j ∈ D → r < t) := by
    by_cases hj : j ∈ D
    · obtain ⟨l,hl,h⟩ := (L j).exists_max_image s (mem_filter.mp hj).2
      refine ⟨s l,fun _ => (hs l).le,fun t => ⟨?_,?_⟩⟩
      · exact fun hp _ => lt_of_not_ge fun ht => (mem_filter.mp hl).2 (hp l ht)
      intro hp b hb
      by_contra hn
      exact (hp hj).not_ge (hb.trans (h b (mem_filter.mpr ⟨mem_univ _,hn⟩)))
    have hall (l) : j ∈ T l := by
      by_contra hn
      exact hj (mem_filter.mpr ⟨mem_univ _,l,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
    exact ⟨0,fun _ => le_rfl,fun _ => ⟨fun _ h => (hj h).elim,fun _ l _ => hall l⟩⟩
  choose u h₀ hu using hmax
  exact ⟨D,u,h₀,hu⟩

lemma grouped_lower (π : Fin n → Fin k) (s : Row m) (T : Fin m → Part k)
    (D : Part k) (u : Row k)
    (hu : ∀ j t, (∀ l, t ≤ s l → j ∈ T l) ↔ (j ∈ D → u j < t)) (a : Row n) :
    markedGroups π s a ≤ T ↔
      ∀ i ∈ univ.filter (fun i => π i ∈ D), u (π i) < a i := by
  constructor
  · intro h i hi
    refine (hu (π i) (a i)).mp ?_ (mem_filter.mp hi).2
    exact fun l hl => h l (mem_image_of_mem π (mem_filter.mpr ⟨mem_univ _,hl⟩))
  intro h l j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact (hu _ _).mpr (fun hd => h i (mem_filter.mpr ⟨mem_univ _,hd⟩)) l (mem_filter.mp hi).2

lemma sets_lower (s : Row m) (T : Fin m → Part k) (D : Part k) (u : Row k)
    (hu : ∀ j t, (∀ l, t ≤ s l → j ∈ T l) ↔ (j ∈ D → u j < t)) (a : Row k) :
    markedSets s a ≤ T ↔ ∀ i ∈ D, u i < a i := by
  constructor
  · intro h i hi
    exact (hu _ _).mp (fun l hl => h l (mem_filter.mpr ⟨mem_univ _,hl⟩)) hi
  intro h l j hj
  exact (hu _ _).mpr (h j) l (mem_filter.mp hj).2

lemma grouped_test (hx : ∀ i, 0 < x i) {π : Fin n → Fin k} (hπ : Function.Surjective π)
    (hs : ∀ l, 0 < s l) (T : Fin m → Part k) :
    (clocks x).real {a | markedGroups π s a ≤ T} =
      (clocks (group x π)).real {a | markedSets s a ≤ T} := by
  obtain ⟨D,u,h₀,hu⟩ := choose_thresholds hs T
  simp_rw [grouped_lower π s T D u hu,sets_lower s T D u hu]
  rw [joint_survival hx _ (fun i => u (π i)) (fun i hi => h₀ _ (mem_filter.mp hi).2),
    joint_survival (group_pos hx hπ) D u h₀,group_sum]

lemma measurable_groups (π : Fin n → Fin k) (s : Row m) (T : Fin m → Part k) :
    MeasurableSet {a | markedGroups π s a = T} :=
  fibers_pi (fun j => fiber_post (arrival_fibers s j) (fun M => M.image π)) T

lemma measurable_sets (s : Row m) (T : Fin m → Part k) :
    MeasurableSet {a : Row k | markedSets s a = T} := fibers_pi (arrival_fibers s) T

lemma grouped_integral (hx : ∀ i, 0 < x i) {π : Fin n → Fin k} (hπ : Function.Surjective π)
    (hs : ∀ l, 0 < s l) (F : (Fin m → Part k) → ℝ) :
    (∫ a, F (markedGroups π s a) ∂clocks x) =
      ∫ a, F (markedSets s a) ∂clocks (group x π) := by
  let : IsProbabilityMeasure (clocks x) := is_prob hx
  let : IsProbabilityMeasure (clocks (group x π)) := is_prob (group_pos hx hπ)
  have h := fibers_of_lower (clocks x) (clocks (group x π)) (markedGroups π s) (markedSets s)
    (measurable_groups π s) (measurable_sets s) (grouped_test hx hπ hs)
  rw [integral_fibers _ _ (measurable_groups π s),integral_fibers _ _ (measurable_sets s)]
  exact sum_congr rfl fun T _ => congrArg (· * F T) (h T)

end

end Entrance.Forward.Nested
