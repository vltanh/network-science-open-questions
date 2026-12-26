module

public import BalancedNets.Permutation

/-! Extremes at a fixed total budget, derived by finite sequences of unit transfers. -/

public section

namespace BalancedNets

open Finset Function

variable {V : Type*} [Fintype V]

/-- Distribute the remainder after division among distinct labels. -/
theorem balanced_exists (V : Type*) [Fintype V] [Nonempty V] (m : ℕ) :
    ∃ c : V → ℕ, Balanced c ∧ ∑ i, c i = m := by
  classical
  have hr : m % Fintype.card V ≤ (univ : Finset V).card := by
    rw [card_univ]
    exact (Nat.mod_lt m Fintype.card_pos).le
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq hr
  refine ⟨fun i => m / Fintype.card V + if i ∈ s then 1 else 0, ?_, ?_⟩
  · intro i j
    dsimp only
    split_ifs <;> omega
  · rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_boole, filter_mem_eq_inter,
      univ_inter, hs, Nat.cast_id, add_comm, Nat.mod_add_div]

private lemma excess {d c : V → ℕ} (hne : d ≠ c) (hm : ∑ x, d x = ∑ x, c x) :
    ∃ i, c i < d i := by
  by_contra h
  have hle (i : V) : d i ≤ c i := le_of_not_gt fun h' => h ⟨i, h'⟩
  apply hne
  funext i
  exact le_antisymm (hle i) (le_of_not_gt fun h' =>
    (sum_lt_sum (fun x _ => hle x) ⟨i, mem_univ _, h'⟩).ne hm)

variable [DecidableEq V]

private lemma change_one (w : V → ℕ → ℕ) (d : V → ℕ) (i : V) (a : ℕ) :
    (∑ x, w x (update d i a x)) + w i (d i) =
      (∑ x, w x (d x)) + w i a := by
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun x => w x (d x)) (mem_univ i)]
  have he : ∑ x ∈ univ.erase i, w x (update d i a x) = ∑ x ∈ univ.erase i, w x (d x) :=
    sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
  rw [he, update_self, add_right_comm]

private lemma change_two (w : V → ℕ → ℕ) (d : V → ℕ) {i j : V} (hij : i ≠ j) (a b : ℕ) :
    (∑ x, w x (put d i j a b x)) + w i (d i) + w j (d j) =
      (∑ x, w x (d x)) + w i a + w j b := by
  have hi := change_one w d i a
  have hj := change_one w (update d i a) j b
  rw [update_of_ne hij.symm] at hj
  unfold put
  omega

lemma put_total (d : V → ℕ) {i j : V} (hij : i ≠ j) (a b : ℕ) :
    (∑ x, put d i j a b x) = (∑ x, put d i j 0 0 x) + a + b := by
  have h := change_two (fun _ a => a) d hij a b
  have h' := change_two (fun _ a => a) d hij 0 0
  omega

lemma sum_put (d : V → ℕ) {i j : V} (hij : i ≠ j) {a b : ℕ}
    (hm : d i + d j = a + b) : ∑ x, put d i j a b x = ∑ x, d x := by
  have he := change_two (fun _ a => a) d hij a b
  omega

omit [Fintype V] in
private lemma keep (d : V → ℕ) (i j : V) : put d i j (d i) (d j) = d := by
  simp [put]

/-- A unit transfer from the larger coordinate cannot decrease the score. -/
def Improving (F : (V → ℕ) → ℝ) : Prop :=
  ∀ (d : V → ℕ) (i j : V), i ≠ j → ∀ a b : ℕ, b ≤ a →
    F (put d i j (a + 1) b) ≤ F (put d i j a (b + 1))

variable {F : (V → ℕ) → ℝ}

/-- Move surplus draws to deficient labels of the specified balanced allocation. -/
lemma Improving.upper (hF : Improving F) (d c : V → ℕ) (hc : Balanced c)
    (hm : ∑ x, d x = ∑ x, c x) : F d ≤ F c := by
  by_cases he : d = c
  · exact le_of_eq (congrArg F he)
  obtain ⟨i, hi⟩ := excess he hm
  obtain ⟨j, hj⟩ := excess (Ne.symm he) hm.symm
  have hij : i ≠ j := fun h => by subst j; omega
  have hgap : d j ≤ d i - 1 := by have := hc j i; omega
  let d' := put d i j (d i - 1) (d j + 1)
  have hs : F d ≤ F d' := by
    have h := hF d i j hij (d i - 1) (d j) hgap
    rw [Nat.sub_add_cancel (by omega), keep] at h
    exact h
  have hm' : ∑ x, d' x = ∑ x, d x := sum_put d hij (by omega)
  have hdec : ∑ x, (d' x - c x) < ∑ x, (d x - c x) := by
    have h := change_two (fun x t => t - c x) d hij (d i - 1) (d j + 1)
    unfold d'
    omega
  exact hs.trans (hF.upper d' c hc (hm'.trans hm))
termination_by ∑ x, (d x - c x)
decreasing_by exact hdec

private lemma outside {d : V → ℕ} {i : V} (he : d ≠ pile i (∑ x, d x)) :
    ∃ j, i ≠ j ∧ 0 < d j := by
  by_contra h
  have hz (j : V) (hj : j ≠ i) : d j = 0 :=
    Nat.eq_zero_of_not_pos fun h' => h ⟨j, hj.symm, h'⟩
  apply he
  funext x
  by_cases hx : x = i
  · subst x
    simp [pile, Fintype.sum_eq_single i hz]
  · simp [pile, hz x hx, hx]

omit [Fintype V] in
private lemma put_max {d : V → ℕ} {i j : V} (hij : i ≠ j) (hmax : ∀ x, d x ≤ d i) :
    let d' := put d i j (d i + 1) (d j - 1)
    ∀ x, d' x ≤ d' i := by
  intro d' x
  have := hmax j
  have := hmax x
  simp only [d', put, update_apply, hij, ite_false, ite_true]
  split_ifs <;> omega

/-- Concentrating every draw at a largest coordinate cannot increase the score. -/
lemma Improving.lower_at_max (hF : Improving F) (d : V → ℕ) (i : V)
    (hmax : ∀ x, d x ≤ d i) : F (pile i (∑ x, d x)) ≤ F d := by
  by_cases he : d = pile i (∑ x, d x)
  · exact le_of_eq (congrArg F he.symm)
  obtain ⟨j, hij, hj⟩ := outside he
  let d' := put d i j (d i + 1) (d j - 1)
  have hgap := hmax j
  have hs : F d' ≤ F d := by
    have h := hF d i j hij (d i) (d j - 1) (by omega)
    rw [Nat.sub_add_cancel hj, keep] at h
    exact h
  have hm' : ∑ x, d' x = ∑ x, d x := sum_put d hij (by omega)
  have hdec : (∑ x, d' x) - d' i < (∑ x, d x) - d i := by
    have htot : d i + d j ≤ ∑ x, d x := by
      have h := change_two (fun _ a => a) d hij 0 0
      omega
    have hi : d' i = d i + 1 := by simp [d', put, hij]
    omega
  have h := hF.lower_at_max d' i (put_max hij hmax)
  rw [hm'] at h
  exact h.trans hs
termination_by (∑ x, d x) - d i
decreasing_by exact hdec

variable (p : Draw V)

private lemma pile_chance (S T : Finset V) (t : ℕ) (i j : V) (m : ℕ) :
    chance p S T t (pile i m) = chance p S T t (pile j m) := by
  by_cases hij : i = j
  · subst j
    rfl
  have hi : pile i m = put (fun _ => 0) i j m 0 := by
    funext x
    by_cases h : x = j
    · subst x
      simp [pile, put, Ne.symm hij]
    · simp [pile, put, update_apply, h]
  have hj : pile j m = put (fun _ => 0) i j 0 m := by
    funext x
    simp [pile, put, update_apply]
  rw [hi, hj, chance_swap p S T t _ hij 0 m]

theorem hit_extrema (S T : Finset V) (t : ℕ)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    chance p S T t (pile i (∑ x, d x)) ≤ chance p S T t d ∧
      chance p S T t d ≤ chance p S T t c := by
  have hF : Improving (chance p S T t) := hit_transfer p S T t
  obtain ⟨j, _, hj⟩ := exists_max_image univ d ⟨i, mem_univ _⟩
  rw [pile_chance p S T t i j]
  exact ⟨hF.lower_at_max d j fun x => hj x (mem_univ _), hF.upper d c hc hm⟩

theorem fraction_extrema (S : Finset V) (t : ℕ)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    fraction p S t (pile i (∑ x, d x)) ≤ fraction p S t d ∧
      fraction p S t d ≤ fraction p S t c := by
  have h (x : V) := hit_extrema p S {x} t d c i hc hm
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun x _ => (h x).1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (sum_le_sum fun x _ => (h x).2) (Nat.cast_nonneg _)⟩

/-- Strict unit improvements characterize every extremizer, including equality at flat budgets. -/
lemma endpoints (strict : ∀ (d : V → ℕ) (i j : V), i ≠ j → ∀ a b : ℕ, b < a →
      F (put d i j (a + 1) b) < F (put d i j a (b + 1)))
    (bounds : ∀ d c : V → ℕ, ∀ i : V, Balanced c → (∑ x, d x) = (∑ x, c x) →
      F (pile i (∑ x, d x)) ≤ F d ∧ F d ≤ F c)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    (F d = F (pile i (∑ x, d x)) ↔ Concentrated d) ∧
    (F d = F c ↔ Balanced d) := by
  obtain ⟨hmin, hmax⟩ := bounds d c i hc hm
  constructor
  · constructor
    · intro he
      by_contra hn
      obtain ⟨u, _, hu⟩ := exists_max_image univ d ⟨i, mem_univ _⟩
      obtain ⟨v, huv, hv⟩ := outside (i := u) (d := d) (fun h => hn ⟨u, h⟩)
      have hvu := hu v (mem_univ _)
      let e := put d u v (d u + 1) (d v - 1)
      have hlt : F e < F d := by
        have h := strict d u v huv (d u) (d v - 1) (by omega)
        rw [Nat.sub_add_cancel hv, keep] at h
        exact h
      have hm' : ∑ x, e x = ∑ x, d x := sum_put d huv (by omega)
      have hle := (bounds e c i hc (hm'.trans hm)).1
      rw [hm', ← he] at hle
      exact hlt.not_ge hle
    · rintro ⟨u, hu⟩
      have he : ∑ x, pile i (∑ x, d x) x = ∑ x, d x := by simp [pile]
      have hle := (bounds _ c u hc (he.trans hm)).1
      rw [he, ← hu] at hle
      exact le_antisymm hle hmin
  · constructor
    · intro he u v
      by_contra h
      have huv : u ≠ v := by intro heq; subst v; omega
      let e := put d u v (d u - 1) (d v + 1)
      have hlt : F d < F e := by
        have h' := strict d u v huv (d u - 1) (d v) (by omega)
        rw [Nat.sub_add_cancel (by omega), keep] at h'
        exact h'
      have hm' : ∑ x, e x = ∑ x, d x := sum_put d huv (by omega)
      have hle := (bounds e c i hc (hm'.trans hm)).2
      rw [← he] at hle
      exact hlt.not_ge hle
    · exact fun hd => le_antisymm hmax (bounds c d i hd hm.symm).2

end BalancedNets
