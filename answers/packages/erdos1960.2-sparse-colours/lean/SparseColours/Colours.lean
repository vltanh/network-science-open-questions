module

public import SparseColours.Pairs

/-! Minimum monochromatic edge cost and activity for a finite palette. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

omit [NeZero q] in
theorem cost_mono {x y : Multiset (Pair V)} (h : x ≤ y) (c : V → Fin q) :
    cost q x c ≤ cost q y c := by
  obtain ⟨z, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp [cost]

theorem exists_opt (x : Multiset (Pair V)) : ∃ c : V → Fin q, cost q x c = opt q x := by
  have h := (Finset.univ.image (cost q x)).min'_mem (Finset.univ_nonempty.image _)
  obtain ⟨c, _, h⟩ := Finset.mem_image.mp h
  exact ⟨c, h⟩

theorem opt_le (x : Multiset (Pair V)) (c : V → Fin q) : opt q x ≤ cost q x c :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)

theorem opt_mono : Monotone (opt (V := V) q) := by
  intro x y h
  obtain ⟨c, hc⟩ := exists_opt q y
  exact (opt_le q x c).trans ((cost_mono q h c).trans hc.le)

omit [NeZero q] in
theorem cost_cons (x : Multiset (Pair V)) (c : V → Fin q) (e : Pair V) :
    cost q (e ::ₘ x) c = (if c e.val.1 = c e.val.2 then 1 else 0) + cost q x c := by
  simp [cost]

theorem opt_succ (x : Multiset (Pair V)) (e : Pair V) :
    opt q (e ::ₘ x) ≤ opt q x + 1 := by
  obtain ⟨c, hc⟩ := exists_opt q x
  refine (opt_le q _ c).trans ?_
  rw [cost_cons, hc]
  split <;> omega

theorem fatal_iff (x : Multiset (Pair V)) (e : Pair V) :
    fatal q x e ↔ ∀ c : V → Fin q, cost q x c = opt q x → c e.val.1 = c e.val.2 := by
  unfold fatal
  constructor
  · intro h c hc
    by_contra hn
    have ht := opt_le q (e ::ₘ x) c
    rw [cost_cons, hc, ite_eq_right hn] at ht
    omega
  · intro h
    obtain ⟨c, hc⟩ := exists_opt q (e ::ₘ x)
    rw [cost_cons] at hc
    have ht := opt_le q x c
    split at hc
    · omega
    · by_contra hn
      have he : cost q x c = opt q x := by omega
      exact absurd (h c he) (by assumption)

theorem active_mono_of_eq {x y : Multiset (Pair V)} (h : x ≤ y)
    (he : opt q x = opt q y) : active q x ⊆ active q y := by
  intro v hv
  obtain ⟨e, hi, hf⟩ := (Finset.mem_filter.mp hv).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, e, hi, ?_⟩
  unfold fatal
  rw [← he]
  exact lt_of_lt_of_le hf (opt_mono q (Multiset.cons_le_cons _ h))

theorem fraction_nonneg (x : Multiset (Pair V)) : 0 ≤ fraction q x := by
  unfold fraction
  positivity

theorem fraction_le_one (x : Multiset (Pair V)) : fraction q x ≤ 1 := by
  exact div_le_one_of_le₀ (by exact_mod_cast (active q x).card_le_univ) (by positivity)

theorem stage_nonneg (r : ℕ) (x : Multiset (Pair V)) : 0 ≤ stage q r x := by
  unfold stage
  split_ifs <;> first | exact fraction_nonneg q x | norm_num

theorem stage_mono (r : ℕ) : Monotone (stage (V := V) q r) := by
  intro x y h
  have hxy := opt_mono q h
  have he : opt q x = opt q y → fraction q x ≤ fraction q y := by
    intro he
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (active_mono_of_eq q h he)
  unfold stage
  split_ifs <;> first | exact he (by omega) | exact fraction_le_one q x |
    exact fraction_nonneg q y | omega | norm_num

theorem feasible_anti (r : ℕ) : Antitone (feasible (V := V) q r) := by
  intro x y h
  have hxy := opt_mono q h
  unfold feasible
  split_ifs <;> first | omega | norm_num

theorem feasible_nonneg (r : ℕ) (x : Multiset (Pair V)) : 0 ≤ feasible q r x := by
  unfold feasible
  split_ifs <;> norm_num

theorem active_at (r : ℕ) (x : Multiset (Pair V)) :
    activity q r x = if opt q x = r then fraction q x else 0 := by
  unfold activity stage feasible
  split_ifs <;> first | omega | simp

end

end SparseColours
