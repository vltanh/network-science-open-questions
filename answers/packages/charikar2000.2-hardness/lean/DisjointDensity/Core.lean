module

public import DisjointDensity.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type}

private def distinctPair (i j : V) : Prop := i ≠ j

private def anchor (C : Finset V) (F : Arc V) : Arc V := fun i j =>
  (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨ (i ∉ C ∧ j ∉ C ∧ F i j)

private theorem core_split (C S T : Finset V) (F : Arc V) :
    edges (anchor C F) S T =
      edges distinctPair (S ∩ C) (T ∩ C) + edges F (S \ C) (T \ C) := by
  let U := ((S ∩ C) ×ˢ (T ∩ C)).filter fun p => distinctPair p.1 p.2
  let W := ((S \ C) ×ˢ (T \ C)).filter fun p => F p.1 p.2
  have hd : Disjoint U W := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hp').1).1).2
      (mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).1).2
  have h : ((S ×ˢ T).filter fun p => anchor C F p.1 p.2) = U ∪ W := by
    ext ⟨i,j⟩
    simp only [U,W,anchor,distinctPair,mem_filter,mem_product,mem_union,mem_sdiff]
    grind
  exact (congrArg card h).trans (card_union_of_disjoint hd)

private theorem clique_count (S C : Finset V) (hs : S ⊆ C) :
    edges distinctPair S C = #S * (#C - 1) := by
  have h : edges distinctPair S C = ∑ i ∈ S, ∑ j ∈ C, if distinctPair i j then 1 else 0 := by
    rw [edges, ← Nat.cast_id (#_), ← sum_boole, sum_product]
  rw [h]
  calc
    _ = ∑ _i ∈ S, (#C - 1) := by
      apply sum_congr rfl
      intro i hi
      have he : C.filter (distinctPair i) = C.erase i := by
        ext j
        simp [distinctPair, ne_comm, and_comm]
      rw [sum_boole, he, card_erase_of_mem (hs hi), Nat.cast_id]
    _ = _ := by simp

/-- Putting the entire clique in both sets realizes the fixed-size score. See `lem:coreLift`. -/
theorem coreLift (V : Type) (F : Arc V) (C X : Finset V) (h : Disjoint X C) :
    let G : Arc V := fun i j =>
      (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨ (i ∉ C ∧ j ∉ C ∧ F i j)
    #(C ∪ X) = #C + #X ∧
      edges G (C ∪ X) (C ∪ X) = #C * (#C - 1) + edges F X X := by
  refine ⟨card_union_of_disjoint h.symm,?_⟩
  change edges (anchor C F) _ _ = _
  rw [core_split, show (C ∪ X) ∩ C = C from inter_eq_right.mpr subset_union_left,
    clique_count C C (Subset.refl _)]
  have he : (C ∪ X) \ C = X := by
    ext x
    simp only [mem_sdiff, mem_union]
    have hh : x ∈ X → x ∉ C := fun hx => disjoint_left.mp h hx
    grind
  rw [he]

private theorem clique_bound (S T C : Finset V) (hs : S ⊆ C) (ht : T ⊆ C) :
    2 * edges distinctPair S T ≤ (#S + #T) * (#C - 1) := by
  have hl : edges distinctPair S T ≤ #S * (#C - 1) := by
    rw [← clique_count _ _ hs]
    exact card_le_card (filter_subset_filter _ (product_subset_product (Subset.refl _) ht))
  have hr : edges distinctPair S T ≤ #T * (#C - 1) := by
    rw [← clique_count _ _ ht]
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨i,j⟩ hp
      simp only [mem_coe, mem_filter, mem_product, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2,hs hp.1.1⟩,Ne.symm hp.2⟩
    · exact Prod.swap_injective.injOn
  rw [add_mul]
  omega


private theorem exterior_bound (F : Arc V) (W X Y Z : Finset V)
    (hw : ∀ i j, F i j → i ∈ W ∧ j ∈ W) (hy : X ⊆ Y) (hz : X ⊆ Z) :
    edges F Y Z ≤ #W^2 ∧
    edges F Y Z ≤ edges F X X + ((#Y-#X) + (#Z-#X)) * #W := by
  constructor
  · rw [sq, ← card_product]
    apply card_le_card
    intro p hp
    exact mem_product.mpr (hw _ _ (mem_filter.mp hp).2)
  have hs : ((Y ×ˢ Z).filter fun p => F p.1 p.2) ⊆
      ((X ×ˢ X).filter fun p => F p.1 p.2) ∪ (((Y \ X) ×ˢ W) ∪ (W ×ˢ (Z \ X))) := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    have hh := hw _ _ hp'
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    simp only [mem_union, mem_filter, mem_product, mem_sdiff]
    grind
  apply (card_le_card hs).trans
  refine (card_union_le _ _).trans ?_
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  rw [card_product, card_product, card_sdiff_of_subset hy, card_sdiff_of_subset hz,
    add_mul, mul_comm (#W)]

private theorem estimate (m n k s t x y e f g : ℕ)
    (hm : 6*n + 1 ≤ m) (hk : k ≤ m)
    (hs : m+k ≤ s) (ht : m+k ≤ t)
    (hx : x ≤ m) (hy : y ≤ m)
    (he : 2*e ≤ (x+y)*(m-1))
    (hf : f ≤ n^2) (hg : f ≤ g + ((s-x-k)+(t-y-k))*n) :
    ((e:ℝ)+f)*(m+k) ≤ ((m:ℝ)*(m-1:ℕ)+g)*Real.sqrt ((s:ℝ)*t) := by
  have hm' : 1 ≤ m := by omega
  let K := (m:ℝ)+k
  let r := min (n:ℝ) ((s:ℝ)+t-2*K)
  have hK : (m:ℝ) ≤ K := by unfold K; simp
  have hn' : 6*(n:ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hk' : K ≤ 2*(m:ℝ) := by unfold K; exact_mod_cast (show m+k ≤ 2*m by omega)
  have hs' : K ≤ (s:ℝ) := by unfold K; exact_mod_cast hs
  have ht' : K ≤ (t:ℝ) := by unfold K; exact_mod_cast ht
  have hr : 0 ≤ r := le_min (by positivity) (by linarith)
  have hr' : r ≤ (n:ℝ) := min_le_left _ _
  have hu : K+r/3 ≤ Real.sqrt ((s:ℝ)*t) := by
    have hgap : K*r ≤ K*(s+t-2*K) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by unfold K; positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hgap, mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ht'),
      mul_nonneg hr (show 0 ≤ 3*K-r by linarith)]
  have he' : 2*(e:ℝ) ≤ ((x:ℝ)+y)*(m-1:ℕ) := by exact_mod_cast he
  have hg' : (f:ℝ) ≤ g + ((s-x-k:ℕ)+(t-y-k:ℕ):ℝ)*n := by exact_mod_cast hg
  rw [Nat.cast_sub (show k ≤ s-x by omega), Nat.cast_sub (show k ≤ t-y by omega),
    Nat.cast_sub (show x ≤ s by omega), Nat.cast_sub (show y ≤ t by omega)] at hg'
  have hx' : (x:ℝ)+y ≤ 2*m := by exact_mod_cast (show x+y ≤ 2*m by omega)
  have hf' : (f:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hf
  rw [Nat.cast_sub hm', Nat.cast_one] at he' ⊢
  have hi : (e:ℝ)+f ≤ (m:ℝ)*(m-1)+g+n*r := by
    unfold r K
    rw [mul_min_of_nonneg _ _ (by positivity), add_min, le_min_iff]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hx' (show 0 ≤ (m:ℝ)-1 by linarith),
        Nat.cast_nonneg (α := ℝ) g]
    · linarith only [he', hg', mul_le_mul_of_nonneg_right hx'
        (show 0 ≤ (m:ℝ)-1-2*n by linarith)]
  have h₀ : 0 ≤ (m:ℝ)*(m-1) + g := by
    exact add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have h₁ : 3 * (n:ℝ)*K ≤ m*(m-1:ℝ) + g := by
    nlinarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg m), Nat.cast_nonneg (α := ℝ) g]
  change ((e:ℝ)+f)*K ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu h₀, mul_le_mul_of_nonneg_right hi
    (show 0 ≤ K by unfold K; positivity), mul_le_mul_of_nonneg_right h₁ hr]


/-- A lower bound on overlap reduces to an induced subgraph of prescribed size.
See `thm:coreBound`. -/
theorem coreBound (V : Type) (F : Arc V) (C W : Finset V) (k : ℕ)
    (hw : ∀ i j, F i j → i ∈ W ∧ j ∈ W)
    (hc : 6 * #W + 1 ≤ #C) (hk : k ≤ #C) (S T : Finset V)
    (hst : #C + k ≤ #(S ∩ T)) :
    let G : Arc V := fun i j =>
      (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨ (i ∉ C ∧ j ∉ C ∧ F i j)
    ∃ X : Finset V, Disjoint X C ∧ #X = k ∧
      (edges G S T : ℝ) * (#C + k) ≤
        ((#C : ℝ) * (#C - 1 : ℕ) + edges F X X) * scale S T := by
  have hi : #((S ∩ T) ∩ C) ≤ #C := card_le_card inter_subset_right
  have hc' := card_sdiff_add_card_inter (S ∩ T) C
  obtain ⟨X,hX,hk'⟩ := exists_subset_card_eq (show k ≤ #((S ∩ T) \ C) by omega)
  have hx : X ⊆ S \ C := hX.trans (sdiff_subset_sdiff inter_subset_left (Subset.refl _))
  have hy : X ⊆ T \ C := hX.trans (sdiff_subset_sdiff inter_subset_right (Subset.refl _))
  refine ⟨X, sdiff_disjoint.mono_left hx, hk', ?_⟩
  obtain ⟨hf,hg⟩ := exterior_bound F W X _ _ hw hx hy
  have hu := clique_bound _ _ C (inter_subset_right (s₁ := S)) (inter_subset_right (s₁ := T))
  have hs : #C+k ≤ #S := hst.trans (card_le_card inter_subset_left)
  have ht : #C+k ≤ #T := hst.trans (card_le_card inter_subset_right)
  have hx' : #(S \ C) = #S - #(S ∩ C) := by
    have := card_sdiff_add_card_inter S C
    omega
  have hy' : #(T \ C) = #T - #(T ∩ C) := by
    have := card_sdiff_add_card_inter T C
    omega
  rw [hx',hy',hk'] at hg
  change (edges (anchor C F) S T : ℝ) * _ ≤ _
  rw [core_split, Nat.cast_add]
  exact estimate _ _ _ _ _ _ _ _ _ _ hc hk hs ht (card_le_card inter_subset_right)
    (card_le_card inter_subset_right) hu hf hg

end DisjointDensity
