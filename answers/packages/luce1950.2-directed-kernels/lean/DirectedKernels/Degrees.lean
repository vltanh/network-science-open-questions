module

public import DirectedKernels.Counts

public section

namespace DirectedKernels.Three

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : V → Finset V} {X Y Z : Finset V} {x y : V}

@[simp] lemma mem_rev : x ∈ rev G y ↔ y ∈ G x := by simp [rev]

@[simp] lemma rev_rev (G : V → Finset V) : rev (rev G) = G := by
  funext v
  ext u
  simp

lemma Within.reverse (h : Within G) : Within (rev G) := by
  intro a b
  simp only [mem_rev]
  rcases h b a with h|⟨u, hu, hv⟩|⟨u, hu, v, hv, hw⟩
  · exact .inl h
  · exact .inr (.inl ⟨u, hv, hu⟩)
  · exact .inr (.inr ⟨v, hw, u, hv, hu⟩)

omit [Fintype V] [DecidableEq V] in
lemma Within.positive (h : Within G) (u : V) : 0 < (G u).card := by
  apply card_pos.mpr
  rcases h u u with h|⟨v, hv, _⟩|⟨v, hv, _⟩
  · exact ⟨_, h⟩
  · exact ⟨_, hv⟩
  · exact ⟨_, hv⟩

omit [DecidableEq V] in
@[simp] lemma mem_low : x ∈ low G ↔ (G x).card = 1 := by simp [low]

@[simp] lemma mem_high : x ∈ high G ↔ x ∉ low G := mem_compl

lemma many (h : Within G) (hx : x ∈ high G) : 2 ≤ (G x).card := by
  have := h.positive x
  rw [mem_high, mem_low] at hx
  omega

lemma add_degrees (G : V → Finset V) : (low G).card + (high G).card = Fintype.card V :=
  card_add_card_compl _

omit [DecidableEq V] in
lemma sum_low (G : V → Finset V) : ∑ u ∈ low G, (G u).card = (low G).card := by
  simpa using sum_const_nat (s := low G) (f := fun u => (G u).card) (m := 1)
    (fun _ h => mem_low.mp h)

lemma split_size (G : V → Finset V) :
    (low G).card + ∑ u ∈ high G, (G u).card = size G := by
  rw [← sum_low G]
  exact sum_add_sum_compl _ _

lemma low_exists (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V) :
    (low G).Nonempty := by
  have ha : (high G).card * 2 ≤ ∑ u ∈ high G, (G u).card := by
    simpa using (high G).card_nsmul_le_sum (fun u => (G u).card) 2 (fun _ hu => many h hu)
  have := split_size G
  have := add_degrees G
  exact card_pos.mp (by omega)

lemma center_iff : x ∈ centers G ↔ ∃ u, G u = {x} := by
  constructor
  · intro hx
    obtain ⟨u, hu, hv⟩ := mem_biUnion.mp hx
    obtain ⟨z, hz⟩ := card_eq_one.mp (mem_low.mp hu)
    rw [hz, mem_singleton] at hv
    exact ⟨u, hv.symm ▸ hz⟩
  · rintro ⟨u, hu⟩
    exact mem_biUnion.mpr ⟨u, by simp [hu], by simp [hu]⟩

lemma center_nonempty (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V) :
    1 ≤ (centers G).card := by
  obtain ⟨u, hu⟩ := low_exists h hs
  obtain ⟨v, hv⟩ := card_eq_one.mp (mem_low.mp hu)
  exact card_pos.mpr ⟨v, center_iff.mpr ⟨u, hv⟩⟩

lemma radius (h : Within G) (hx : x ∈ centers G) (y : V) :
    y = x ∨ y ∈ G x ∨ ∃ z ∈ G x, y ∈ G z := by
  obtain ⟨u, hu⟩ := center_iff.mp hx
  simpa [hu] using h u y

lemma center_high (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V) :
    centers G ⊆ high G := by
  intro x hx
  rw [mem_high]
  intro hl
  obtain ⟨y, hy⟩ := card_eq_one.mp (mem_low.mp hl)
  have ht : univ ⊆ insert x (insert y (G y)) := by
    intro v _
    simpa [hy] using radius h hx v
  have ht' := card_le_card ht
  rw [card_univ] at ht'
  have hu := card_insert_le x (insert y (G y))
  have hv := card_insert_le y (G y)
  have he : (univ.erase y).card ≤ ∑ z ∈ univ.erase y, (G z).card := by
    simpa using (univ.erase y).card_nsmul_le_sum (fun z => (G z).card) 1
      (fun v _ => h.positive v)
  have hd := card_erase_add_one (mem_univ y)
  rw [card_univ] at hd
  have hq := univ.sum_erase_add (fun v => (G v).card) (mem_univ y)
  unfold size at hs
  omega

omit [Fintype V] in
lemma card_as_sum (X Y : Finset V) :
    (X ∩ Y).card = ∑ v ∈ X, if v ∈ Y then 1 else (0 : ℕ) := by
  rw [← sum_filter]
  have h : {v ∈ X | v ∈ Y} = X ∩ Y := by ext; simp
  simp [h]

lemma flip_arcs (G : V → Finset V) (X Y : Finset V) :
    arcs G X Y = arcs (rev G) Y X := by
  unfold arcs
  simp only [inter_comm (G _), inter_comm (rev G _), card_as_sum, mem_rev]
  rw [sum_comm]

lemma rev_size (G : V → Finset V) : size (rev G) = size G := by
  simpa [arcs, size, eq_comm] using flip_arcs G univ univ

omit [Fintype V] in
lemma add_arcs (G : V → Finset V) (Z : Finset V) (h : X ⊆ Y) :
    arcs G (Y \ X) Z + arcs G X Z = arcs G Y Z := sum_sdiff h

omit [Fintype V] in
lemma mono_arcs (G : V → Finset V) {T : Finset V} (h : X ⊆ Y) (g : Z ⊆ T) :
    arcs G X Z ≤ arcs G Y T := by
  refine le_trans ?_ (sum_le_sum_of_subset (f := fun x => (G x ∩ T).card) h)
  exact sum_le_sum fun _ _ => card_le_card (inter_subset_inter (fun _ h => h) g)

lemma no_low_arc (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V)
    (hx : x ∈ low G) : G x ⊆ high G :=
  fun _ hv => center_high h hs (mem_biUnion.mpr ⟨_, hx, hv⟩)

lemma count_internal (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V) :
    arcs G (high G) (high G) + (∑ u ∈ low G, (rev G u).card) + (low G).card = size G := by
  have hl : arcs G (high G) (low G) = ∑ u ∈ low G, (rev G u).card := by
    rw [flip_arcs]
    refine sum_congr rfl ?_
    intro x hx
    apply congrArg Finset.card
    exact inter_eq_left.mpr fun y hy => mem_high.mpr fun h' =>
      (mem_high.mp (no_low_arc h hs h' (mem_rev.mp hy))) hx
  have ht : arcs G (high G) (high G) + arcs G (high G) (low G) =
      ∑ x ∈ high G, (G x).card := by
    unfold arcs
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x _
    have he : G x ∩ high G = G x \ low G := by ext; simp
    rw [he, Nat.add_comm]
    exact card_inter_add_card_sdiff _ _
  have := split_size G
  omega

end DirectedKernels.Three
