module

public import PseudoCuts.Basics

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

/-- The edge count in U together with all its outgoing edges is at most
the number of vertices they touch, including U itself. -/
def SparseCuts (G : Graph V) (m : ℕ) : Prop :=
  ∀ U : Finset V, 2 * #U ≤ Fintype.card V → #(boundary G U) ≤ m →
    (∑ i ∈ U, degree G i) + crossing G U ≤ 2 * (#U + #(boundary G U))

theorem support_bound (G : Graph V) (i : V) :
    #(boundary G {i}) ≤ degree G i := by
  have le : boundary G {i} ⊆ univ.filter (fun j ↦ 0 < G i j) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩
  refine (card_le_card le).trans ?_
  rw [card_filter]
  exact sum_le_sum fun j _ ↦ by split <;> omega

theorem support_outside (G : Graph V) (U : Finset V) {i : V} (hi : i ∈ U) :
    #(boundary G {i}) + 1 ≤ #U + ∑ j ∈ Uᶜ, G i j := by
  have le : boundary G {i} ⊆ (U.erase i) ∪ Uᶜ.filter (fun j ↦ 0 < G i j) := by
    intro x hx
    obtain ⟨hl, hr⟩ := mem_filter.mp hx
    by_cases h : x ∈ U
    · exact mem_union_left _ (mem_erase.mpr ⟨by simpa using hl, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h, by simpa using hr⟩)
  have p := (card_le_card le).trans (card_union_le _ _)
  have q : #(Uᶜ.filter (fun j ↦ 0 < G i j)) ≤ ∑ j ∈ Uᶜ, G i j := by
    rw [card_filter]
    exact sum_le_sum fun j _ ↦ by split <;> omega
  have := card_erase_add_one hi
  omega

theorem support_vertex (hg : Valid G) (lo : ∀ i, 3 ≤ degree G i) (hi : ∀ i, degree G i ≤ R)
    (sp : SparseCuts G (R + k)) (hn : 2 ≤ Fintype.card V) (q : ℕ) :
    Vertex G q ↔ ∀ i, q ≤ #(boundary G {i}) := by
  constructor
  · exact fun h i ↦ h _ (singleton_nonempty i) (by simpa using hn)
  intro h U hu hh
  obtain ⟨i, hU⟩ := hu
  by_contra hq
  have hR := ((h i).trans (support_bound G i)).trans (hi i)
  have hs := sp U hh (by omega)
  have a := sum_lower U (f := degree G) fun i _ ↦ lo i
  have b := sum_lower U (f := degree G) fun i _ ↦ (h i).trans (support_bound G i)
  have c := sum_lower U (a := q + 1)
    (f := fun i ↦ #U + ∑ j ∈ Uᶜ, G i j)
    fun i hi ↦ (Nat.add_le_add_right (h i) _).trans (support_outside G U hi)
  simp [sum_add_distrib] at c
  have n : #U ≤ #(boundary G U) := by
    have := (boundary_bounds hg U).1
    omega
  have h1 : 0 < #U := card_pos.mpr ⟨i, hU⟩
  by_cases h2 : #U = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h2
    exact hq (h x)
  unfold crossing at hs
  have p : 2 ≤ #U := by omega
  have t := Nat.mul_le_mul_left #U (show #(boundary G U) + 1 ≤ q by omega)
  nlinarith

omit [Fintype V] in
theorem Cyclic.mono (h : Cyclic G U) (le : U ⊆ A) : Cyclic G A := by
  obtain ⟨B, hb, hp⟩ := h
  exact ⟨B, hb.trans le, hp⟩

theorem Cost.on_side (h : Cost G k) (lo : ∀ i, 3 ≤ degree G i) (c : Cyclic G U) :
    2 * #U + k ≤ ∑ i ∈ U, degree G i := by
  obtain ⟨A, hl, hp, he⟩ := c
  have h1 := h A hp he
  have h2 := sum_lower (U \ A) (f := degree G) fun i _ ↦ lo i
  rw [← sum_sdiff hl, ← card_sdiff_add_card_eq_card hl]
  omega

theorem large_rest (h : Valid G) (lo : ∀ i, 3 ≤ degree G i)
    (hi : ∀ i, degree G i ≤ R) (hn : (R + 1) * #A < Fintype.card V) :
    Cyclic G Aᶜ := by
  have ha : #A * R < #Aᶜ := by
    rw [card_compl]
    rw [add_mul, one_mul, mul_comm] at hn
    omega
  have hc : crossing G Aᶜ ≤ #A * R := by
    rw [cross_symm h]
    have he := add_volume G A
    exact ((Nat.le_add_left _ _).trans_eq he).trans (sum_upper _ fun i _ ↦ hi i)
  have hb := add_volume G Aᶜ
  have hv := sum_lower Aᶜ (f := degree G) fun i _ ↦ lo i
  exact ⟨Aᶜ, Subset.rfl, card_pos.mp (by omega), by omega⟩

theorem cost_necessary (h : Valid G) (lo : ∀ i, 3 ≤ degree G i)
    (hi : ∀ i, degree G i ≤ R) (hn : (R + 1) * (2 * k) < Fintype.card V)
    (cut : CyclicEdge G k ∨ CyclicVertex G k) : Cost G k := by
  intro A ha he
  by_contra hn'
  have a := add_volume G A
  have b := sum_lower A (f := degree G) fun i _ ↦ lo i
  have le := (boundary_bounds h A).1
  have hs : #(A ∪ boundary G A) ≤ 2 * k := (card_union_le _ _).trans (by omega)
  have q := (Nat.mul_le_mul_left _ hs).trans_lt hn
  have c := large_rest h lo hi q
  have h1 : 2 * #A ≤ Fintype.card V := by nlinarith
  have h2 : Cyclic G A := ⟨A, Subset.rfl, ha, he⟩
  rcases cut with te | tv
  · have ht := te A h1 h2 (c.mono (compl_subset_compl.mpr subset_union_left))
    omega
  · have ht := tv A h1 h2 c
    omega

theorem cost_sufficient (h : Valid G) (lo : ∀ i, 3 ≤ degree G i)
    (sp : SparseCuts G (R + k)) (ct : Cost G k) :
    CyclicEdge G k ∧ CyclicVertex G k := by
  have f (U : Finset V) (hh : 2 * #U ≤ Fintype.card V) (c : Cyclic G U) :
      k ≤ #(boundary G U) := by
    by_contra hp
    have hs := sp U hh (by omega)
    have hl := (boundary_bounds h U).1
    have hc := ct.on_side lo c
    omega
  exact ⟨fun U hh c _ ↦ (f U hh c).trans (boundary_bounds h U).1, fun U hh c _ ↦ f U hh c⟩

/-- Local sparsity determines both kinds of cut. See `lem:criterion`. -/
theorem predict (h : Valid G) (lo : ∀ i, 3 ≤ degree G i) (hi : ∀ i, degree G i ≤ R)
    (hn : 2 + (R + 1) * (2 * k) ≤ Fintype.card V) (sp : SparseCuts G (R + k)) :
    Predicts G k := by
  have a := cost_necessary (k := k) h lo hi (by omega)
  have b := cost_sufficient h lo sp
  exact ⟨support_vertex h lo hi sp (by omega), ⟨fun p ↦ a (.inl p), fun p ↦ (b p).1⟩,
    ⟨fun p ↦ a (.inr p), fun p ↦ (b p).2⟩⟩

end PseudoCuts
