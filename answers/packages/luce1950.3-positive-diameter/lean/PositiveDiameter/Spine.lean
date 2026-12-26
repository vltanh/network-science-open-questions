module

public import PositiveDiameter.Witness

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} {n : ℕ} {P : Profile V n} {x : V}

lemma Profile.bounded (P : Profile V n) (x : V) : P.level x ≤ n ∧ P.target x ≤ n := by
  unfold target
  by_cases ht : x = P.terminal
  · subst x
    by_cases he : P.terminal = P.root
    · simp [he, P.initial]
    · simp [P.finalLevel he]
  by_cases hx : x = P.root
  · rw [ite_eq_right ht, hx, P.initial]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · simp [ht, (P.interior x hx ht).2.le]

lemma Profile.internal (h : 0 < P.level x ∧ P.level x < n) :
    x ≠ P.root ∧ x ≠ P.terminal ∧ P.target x = P.level x := by
  have hr : x ≠ P.root := by
    intro e
    have := P.initial
    subst x
    omega
  have ht : x ≠ P.terminal := by
    intro e
    subst x
    have := P.finalLevel hr
    omega
  exact ⟨hr, ht, by simp [target, ht]⟩

lemma Profile.point_level {i : ℕ} (P : Profile V n) (h : i ∈ range (n - 1)) :
    P.level (P.point i) = i + 1 := by
  rw [mem_range] at h
  have hi : i + 1 < n := by omega
  unfold point
  rw [dite_eq_left hi]
  exact Classical.choose_spec (P.filled (i + 1) (Nat.succ_pos _) hi)

lemma Profile.point_inside {i : ℕ} (P : Profile V n) (h : i ∈ range (n - 1)) :
    0 < P.level (P.point i) ∧ P.level (P.point i) < n := by
  rw [P.point_level h]
  rw [mem_range] at h
  omega

lemma Profile.point_injective (P : Profile V n) :
    Set.InjOn P.point ↑(range (n - 1)) := by
  intro i hi j hj he
  have ha := P.point_level hi
  have hb := P.point_level hj
  rw [he] at ha
  omega

lemma Profile.sum_spine (P : Profile V n) (f : V → ℕ) :
    (∑ v ∈ P.spine, f v) + (if P.terminal = P.root then f P.root else 0) =
    f P.root + (∑ i ∈ range (n - 1), f (P.point i)) + f P.terminal := by
  have hr : P.root ∉ (range (n - 1)).image P.point := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact (internal (P.point_inside hi)).1 he
  have ht : P.terminal ∉ (range (n - 1)).image P.point := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact (internal (P.point_inside hi)).2.1 he
  unfold spine
  by_cases he : P.terminal = P.root
  · rw [ite_eq_left he, he, insert_idem, sum_insert hr, sum_image P.point_injective]
  · have hu := mt mem_insert.mp (not_or.mpr ⟨he, ht⟩)
    rw [ite_eq_right he, sum_insert hu, sum_insert hr, sum_image P.point_injective]
    omega

lemma Profile.spine_sources (P : Profile V n) (hn : 1 ≤ n) (f : ℕ → ℕ) (hf : f n = 0) :
    ∑ v ∈ P.spine, f (P.level v) = ∑ i ∈ range n, f i := by
  have he := P.sum_spine fun v => f (P.level v)
  have hi : (∑ i ∈ range (n - 1), f (P.level (P.point i))) =
      ∑ i ∈ range (n - 1), f (i + 1) :=
    sum_congr rfl fun _ h => by rw [P.point_level h]
  have hr := sum_range_succ' f (n - 1)
  rw [Nat.sub_add_cancel hn] at hr
  rw [hi, P.initial] at he
  by_cases h : P.terminal = P.root
  · rw [ite_eq_left h, h, P.initial] at he
    omega
  · rw [ite_eq_right h, P.finalLevel h, hf] at he
    omega

lemma Profile.spine_targets (P : Profile V n) (hn : 1 ≤ n) (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ v ∈ P.spine, f (P.target v) = ∑ i ∈ range n, f (i + 1) := by
  have he := P.sum_spine fun v => f (P.target v)
  have hi : (∑ i ∈ range (n - 1), f (P.target (P.point i))) =
      ∑ i ∈ range (n - 1), f (i + 1) :=
    sum_congr rfl fun _ h => by rw [(internal (P.point_inside h)).2.2, P.point_level h]
  have hr := sum_range_succ (fun i => f (i + 1)) (n - 1)
  rw [Nat.sub_add_cancel hn] at hr
  rw [hi, P.terminal_target] at he
  by_cases h : P.terminal = P.root
  · rw [ite_eq_left h] at he
    omega
  · have hu : P.target P.root = 0 := by simp [target, Ne.symm h, P.initial]
    rw [ite_eq_right h, hu, hf] at he
    omega

variable [Fintype V]

theorem order (P : Profile V n) (hn : 1 ≤ n) :
    Fintype.card V + P.diag = n + 1 + P.extras.card := by
  have he := P.sum_spine fun _ => 1
  have hh := P.spine.card_compl_add_card
  simp only [← card_eq_sum_ones, card_range] at he
  unfold Profile.diag Profile.extras
  omega

lemma Profile.extra_inside (h : x ∈ P.extras) : 0 < P.level x ∧ P.level x < n := by
  have hh : x ∉ P.spine := mem_compl.mp h
  apply P.interior
  · intro he
    apply hh
    simp [spine, he]
  · intro he
    apply hh
    simp [spine, he]

end PositiveDiameter
