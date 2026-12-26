module

public import OrderedFlags.Mass

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

variable {S : Set (Flag F V)} {r j : ℕ}

omit [FiniteDimensional F V] [Fintype F] in
private lemma poor_fiber {E : Finset (Flag F V)} {a : Dual F V}
    (hE : ∀ e ∈ E, Eligible S e ∧ height S e.val.1 ≤ j ∧ e.val.2 = a) :
    #E ≤ hit (weight S D j) a := by
  let p (e : Flag F V) := e.val.1
  have hi : Set.InjOn p E := by
    intro e he e' he' h
    exact Subtype.ext (Prod.ext h ((hE e he).2.2.trans (hE e' he').2.2.symm))
  rw [← card_image_of_injOn hi]
  calc
    _ = ∑ _ ∈ E.image p, (1 : ℕ) := by simp
    _ ≤ ∑ b ∈ E.image p, if a b = 1 then weight S D j b else 0 := by
      apply sum_le_sum
      intro b hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      obtain ⟨h,hj,rfl⟩ := hE e he
      rw [ite_eq_left e.property]
      exact wt_super h hj
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

lemma poor_pairs (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hd : 2 ≤ D) {E : Finset (Flag F V)}
    (hE : ∀ e ∈ E, Eligible S e ∧ height S e.val.1 ≤ j ∧
      e.val.2 ∈ poor q (weight S D j)) :
    #E ≤ 4 * 2 ^ D * q ^ D := by
  let P : Finset (Dual F V) := poor q (weight S D j)
  have hb := poor_bound hq hD hd (weight S D j) (B := 2 ^ D) (fun _ => weight_le)
  have hp : 0 < q := hq ▸ Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q by positivity)
  calc
    _ = ∑ a ∈ P, 2*q * #(E.filter fun e => e.val.2 = a) := by
      rw [← mul_sum]
      exact congrArg _ (card_eq_sum_card_fiberwise (f := fun e : Flag F V => e.val.2)
        (s := E) (t := P) fun e he => (hE e he).2.2)
    _ ≤ ∑ _ ∈ P, mass S D j := by
      apply sum_le_sum
      intro a ha
      refine le_trans (Nat.mul_le_mul_left _ (poor_fiber (S := S) (j := j) (a := a)
        (D := D) ?_)) (mem_filter.mp ha).2
      intro e he
      obtain ⟨he,h⟩ := mem_filter.mp he
      exact ⟨(hE _ he).1,(hE _ he).2.1,h⟩
    _ = #P * mass S D j := by simp
    _ ≤ 8 * q * q ^ D * 2 ^ D := hb
    _ = _ := by ring

lemma restricted_pairs (hq : Fintype.card F = q) (hD : finrank F V = D)
    {E : Finset (Flag F V)} {B : Finset V} (hr : r ≤ D) (hj : r ≤ j)
    (hB : #B ≤ 4 * q ^ j)
    (hE : ∀ e ∈ E, Eligible S e ∧ height S e.val.1 = r ∧ e.val.1 ∈ B) :
    #E ≤ 4 * q ^ D * q ^ (j - r) := by
  calc
    _ ≤ q ^ (D - r) * #B := by
      apply card_le_mul_card_image_of_maps_to
        (f := fun e : Flag F V => e.val.1) (fun e he => (hE e he).2.2)
      intro b _
      let T := E.filter fun e => e.val.1 = b
      rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
      · change #T ≤ _
        simp [ht]
      obtain ⟨hz,hb⟩ := mem_filter.mp hz
      have hbr : height S b = r := hb ▸ (hE z hz).2.1
      rw [← hbr]
      refine le_trans ?_ (faces_le (checks S b) hq hD)
      apply card_le_card_of_injOn (fun e => e.val.2)
      · intro e he
        obtain ⟨he,hb'⟩ := mem_filter.mp he
        apply mem_filter.mpr
        exact ⟨mem_univ _,hb' ▸ checks_eligible (hE e he).1⟩
      intro e he e' he' h
      exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) h)
    _ ≤ q ^ (D - r) * (4 * q ^ j) := Nat.mul_le_mul_left _ hB
    _ = _ := by
      rw [mul_left_comm,← pow_add,mul_assoc 4,← pow_add,show D - r + j = D + (j - r) by omega]

/-- An admissible next flag of rank `r` whose tests first stop at level `j`.
Level `D` ends the tests whether or not the flag is exceptional. -/
def bucket (S : Set (Flag F V)) (q D r j : ℕ) : Finset (Flag F V) :=
  univ.filter fun e => Eligible S e ∧ height S e.val.1 = r ∧ r ≤ j ∧
    (j = D ∨ ¬Passes S q D j e) ∧ ∀ i, r ≤ i → i < j → Passes S q D i e

lemma bucket_le (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hd : 2 ≤ D) (hj : j ≤ D) :
    #(bucket S q D r j) ≤ (8 * 2 ^ D * q ^ D) * q ^ (j - r) := by
  let T := bucket S q D r j
  by_cases hr : r ≤ j
  swap
  · simp [bucket,hr]
  let E := T.filter fun e => e.val.2 ∈ poor q (weight S D j)
  let E' := T.filter fun e => e.val.2 ∉ poor q (weight S D j)
  have hE : #E ≤ 4 * 2 ^ D * q ^ D := by
    apply poor_pairs (S := S) (j := j) hq hD hd
    intro e he
    obtain ⟨ht,h⟩ := mem_filter.mp he
    obtain ⟨_,he',h',-⟩ := mem_filter.mp ht
    exact ⟨he',h'.le.trans hr,h⟩
  let B := if j = D then (univ : Finset V) else popular S q D j
  have hB : #B ≤ 4 * q ^ j := by
    unfold B
    split
    · rename_i h
      rw [h,card_univ,card_vector hq hD]; omega
    · exact popular_le hq
  have hE' : #E' ≤ 4 * q ^ D * q ^ (j-r) := by
    apply restricted_pairs (S := S) hq hD (hr.trans hj) hr hB
    intro e he
    obtain ⟨ht,h⟩ := mem_filter.mp he
    obtain ⟨_,he',h',-,hs,-⟩ := mem_filter.mp ht
    refine ⟨he',h',?_⟩
    unfold B
    split
    · exact mem_univ _
    · rename_i hen
      exact Classical.byContradiction fun hn => (hs.resolve_left hen) ⟨h,hn⟩
  have hp : 0 < q := hq ▸ Fintype.card_pos
  calc
    _ = #E + #E' := (card_filter_add_card_filter_not (s := T)
      (fun e => e.val.2 ∈ poor q (weight S D j))).symm
    _ ≤ 4 * 2 ^ D * q ^ D + 4 * q ^ D * q ^ (j-r) := Nat.add_le_add hE hE'
    _ ≤ 4 * 2 ^ D * q ^ D * q ^ (j-r) + 2 ^ D * (4 * q ^ D * q ^ (j-r)) := by
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
        (Nat.le_mul_of_pos_left _ (by positivity))
    _ = _ := by ring

omit [FiniteDimensional F V] in
lemma first_stop (S : Set (Flag F V)) (q : ℕ) (e : Flag F V) (he : Eligible S e)
    (h : height S e.val.1 ≤ D) :
    ∃ r ∈ range (D+1), ∃ j ∈ range (D+1), e ∈ bucket S q D r j := by
  let r := height S e.val.1
  let T := (range (D+1)).filter fun j => r ≤ j ∧ (j = D ∨ ¬Passes S q D j e)
  have ht : T.Nonempty := ⟨D,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _), h, .inl rfl⟩⟩
  let j := T.min' ht
  have hj : j ∈ T := min'_mem _ _
  obtain ⟨hj',hrj,hs⟩ := mem_filter.mp hj
  refine ⟨r,mem_range.mpr (Nat.lt_succ_of_le h), j,hj',
    mem_filter.mpr ⟨mem_univ _,he,rfl,hrj,hs,?_⟩⟩
  intro i hri hij
  by_contra hn
  have hi : i ∈ T := mem_filter.mpr
    ⟨mem_range.mpr (hij.trans (mem_range.mp hj')),hri,.inr hn⟩
  exact hij.not_ge (min'_le _ _ hi)

end
end OrderedFlags
