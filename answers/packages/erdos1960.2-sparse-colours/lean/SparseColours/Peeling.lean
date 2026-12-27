module

public import SparseColours.Hitting

/-! Simultaneous cost preservation under deleting bystanders. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

omit [NeZero q] in
theorem available (x : Multiset (Pair V)) (v : V) (c : V → Fin q)
    (h : (star x v).card < q) :
    ∃ d : Fin q, ∀ e ∈ x, incident v e = true → d ≠ c (other v e) := by
  let m := (star x v).map (fun e => c (other v e))
  have hm : m.card < q := by simpa only [m, Multiset.card_map] using h
  have hlt : m.toFinset.card < (Finset.univ : Finset (Fin q)).card := by
    simpa using lt_of_le_of_lt m.toFinset_card_le hm
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨d, fun e he hi heq => hd ?_⟩
  rw [heq, Multiset.mem_toFinset]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨he, hi⟩)

omit [NeZero q] in
theorem recolour (x : Multiset (Pair V)) (v : V) (c : V → Fin q) (d : Fin q)
    (h : ∀ e ∈ x, incident v e = true → d ≠ c (other v e)) :
    cost q x (fun w => if v = w then d else c w) = cost q (dropAt x v) c := by
  induction x using Multiset.induction_on with
  | empty => simp [cost, dropAt]
  | cons e x ih =>
    have hne := (Finset.mem_offDiag.mp e.property).2.2
    rw [cost_cons, ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))]
    by_cases hi : incident v e = true
    · have hc := h e (Multiset.mem_cons_self _ _) hi
      unfold dropAt
      rw [Multiset.filter_cons_of_neg x (not_not.mpr hi)]
      have ho : v = e.val.1 ∨ v = e.val.2 := by simpa [incident] using hi
      rcases ho with hv | hv
      · have h' : v ≠ e.val.2 := by grind
        simp only [other, ite_eq_left hv] at hc
        simp only [ite_eq_left hv, ite_eq_right h', ite_eq_right hc, zero_add]
      · have h' : v ≠ e.val.1 := by grind
        simp only [other, ite_eq_right h'] at hc
        simp only [ite_eq_right h', ite_eq_left hv, ite_eq_right (Ne.symm hc), zero_add]
    · have ho : v ≠ e.val.1 ∧ v ≠ e.val.2 := by simpa [incident] using hi
      unfold dropAt
      rw [Multiset.filter_cons_of_pos x hi, cost_cons, ite_eq_right ho.1, ite_eq_right ho.2]

theorem peel_one (x : Multiset (Pair V)) (v : V) (h : (star x v).card < q) :
    opt q x = opt q (dropAt x v) := by
  refine le_antisymm ?_ (opt_mono q (Multiset.filter_le _ x))
  obtain ⟨c, hc⟩ := exists_opt q (dropAt x v)
  obtain ⟨d, hd⟩ := available q x v c h
  refine (opt_le q x (fun w => if v = w then d else c w)).trans ?_
  rw [recolour q x v c d hd, hc]

theorem peel_all {x y : Multiset (Pair V)} {vs : List V}
    (h : peelable q vs x) (hy : y ≤ x) : opt q y = opt q (prune vs y) := by
  induction vs generalizing x y with
  | nil => rfl
  | cons v vs ih =>
    rw [peelable] at h
    rw [prune, peel_one q y v (lt_of_le_of_lt
      (Multiset.card_le_card (Multiset.filter_le_filter _ hy)) h.1)]
    exact ih h.2 (Multiset.filter_le_filter _ hy)

theorem retain_cost {x y z : Multiset (Pair V)} {vs : List V}
    (h : peelable q vs x) (hy : y ≤ x) (lo : prune vs y ≤ z) (hi : z ≤ y) :
    opt q z = opt q y := by
  apply le_antisymm (opt_mono q hi)
  rw [peel_all q h hy]
  exact opt_mono q lo

end

end SparseColours
