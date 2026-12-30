module

public import MayerRatios.Leaves
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace MayerRatios.Tree

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private def marked {α : Type} [Fintype α] (m : α → Finset ι) (s : Finset ι) :=
  univ.filter fun a => s ⊆ m a

omit [Fintype ι] in
private lemma mem_marked {α : Type} [Fintype α] (m : α → Finset ι) (s : Finset ι)
    (a : α) : a ∈ marked m s ↔ s ⊆ m a := by simp [marked]

private lemma marked_sum {α : Type} [Fintype α] (m : α → Finset ι)
    (h : ∀ a, (m a).Nonempty) :
    ∑ s ∈ (univ : Finset ι).powerset, (-1:ℤ)^#s * #(marked m s) = 0 := by
  have step (s : Finset ι) :
      (-1:ℤ)^#s * #(marked m s) = ∑ a, if s ⊆ m a then (-1:ℤ)^#s else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp_rw [step]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [← sum_filter]
  have eq : ((univ : Finset ι).powerset.filter (fun s => s ⊆ m a)) = (m a).powerset := by
    ext s
    simp
  rw [eq, sum_powerset_neg_one_pow_card_of_nonempty (h a)]

private lemma recover {α β : Type} [Fintype α] [Fintype β] (m : α → Finset ι)
    (n : β → Finset ι) (hm : ∀ a, (m a).Nonempty) (hn : ∀ b, (n b).Nonempty)
    (h : ∀ s, s.Nonempty → #(marked m s) = #(marked n s)) :
    Fintype.card α = Fintype.card β := by
  have eq := (marked_sum m hm).trans (marked_sum n hn).symm
  have z : ∅ ∈ (univ : Finset ι).powerset := by simp
  rw [← add_sum_erase _ _ z, ← add_sum_erase _ (fun s => (-1:ℤ)^#s * #(marked n s)) z] at eq
  have rest :
      (∑ s ∈ (univ : Finset ι).powerset.erase ∅, (-1:ℤ)^#s * #(marked m s)) =
      (∑ s ∈ (univ : Finset ι).powerset.erase ∅, (-1:ℤ)^#s * #(marked n s)) := by
    exact sum_congr rfl fun s hs => by
      rw [h s (ne_empty_iff_nonempty.mp (mem_erase.mp hs).1)]
  rw [rest, add_left_inj] at eq
  simpa [marked] using eq

private def unused {n : ℕ} (w : Fin n → Option ι) :=
  univ.filter fun i => ∀ j, w j ≠ some i

private lemma unused_nonempty {n : ℕ} (hι : Fintype.card ι = n+1)
    (w : Fin n → Option ι) : (unused w).Nonempty := by
  by_contra h
  have sub : (univ : Finset ι).image some ⊆ univ.image w := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    by_contra h'
    exact h ⟨i, mem_filter.mpr ⟨mem_univ _,fun j hj => h' (mem_image.mpr
      ⟨j,mem_univ _,hj⟩)⟩⟩
  have c := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (Option.some_injective _), card_univ, card_univ,
    Fintype.card_fin, hι] at c
  omega

private lemma words_avoiding (n : ℕ) (s : Finset ι) :
    #(marked (unused (n := n)) s) = (Fintype.card (Option ι) - #s)^n := by
  let A := (univ : Finset (Option ι)) \ s.image some
  have eq : marked (unused (n := n)) s = Fintype.piFinset fun _ : Fin n => A := by
    ext w
    simp only [mem_marked,mem_univ,true_and,Fintype.mem_piFinset,A,mem_sdiff]
    unfold unused
    constructor
    · intro sub j h
      obtain ⟨i, hi, eq⟩ := mem_image.mp h
      exact (mem_filter.mp (sub hi)).2 j eq.symm
    · intro h i hi
      exact mem_filter.mpr ⟨mem_univ _, fun j eq => h j (mem_image.mpr ⟨i,hi,eq.symm⟩)⟩
  rw [eq,Fintype.card_piFinset_const]
  simp [A,card_sdiff_of_subset,card_image_of_injective _ (Option.some_injective _)]

private lemma leaves_nonempty (hι : 0 < Fintype.card ι) (t : Tree ι) :
    t.leaves.Nonempty := by
  have := Fintype.card_pos_iff.mp hι
  obtain ⟨i,_,hi⟩ := exists_max_image univ t.depth univ_nonempty
  refine ⟨i,(mem_leaves t i).mpr fun j h => ?_⟩
  have e := t.level_step j
  rw [h,level_some] at e
  have := hi j (mem_univ _)
  omega

private lemma marked_relabel (e : ι ≃ κ) (s : Finset ι) :
    #(marked leaves s) = #(marked leaves (s.map e.toEmbedding)) := by
  refine card_bijective (relabel e) (relabel e).bijective fun t => ?_
  simp only [mem_marked,map_eq_image,image_subset_iff,Equiv.coe_toEmbedding,leaves_relabel]
  rfl

private lemma remove_leaf (s : Finset (Option ι)) (h : none ∈ s) :
    #(marked leaves s) =
      #(marked leaves s.eraseNone) * (Fintype.card (Option ι) - #s.eraseNone) := by
  let A := (univ : Finset (Option ι)) \ s.eraseNone.image some
  have hA : #A = Fintype.card (Option ι) - #s.eraseNone := by
    simp [A,card_sdiff_of_subset,card_eraseNone_eq_card_erase]
  have ok (t : Tree ι) (p : Option ι) :
      (t,p) ∈ (marked leaves s.eraseNone) ×ˢ A ↔ t.attach p ∈ marked leaves s := by
    simp only [marked,mem_product,mem_filter,mem_univ,true_and,A,mem_sdiff]
    constructor
    · rintro ⟨ht,hp⟩ (_|i) hi
      · exact new_leaf ..
      · have hi' := mem_eraseNone.mpr hi
        exact (old_leaf ..).mpr ⟨fun e => hp (mem_image.mpr ⟨i,hi',e.symm⟩), ht hi'⟩
    · intro ht
      refine ⟨fun i hi => ((old_leaf ..).mp (ht (mem_eraseNone.mp hi))).2, ?_⟩
      rintro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact ((old_leaf ..).mp (ht (mem_eraseNone.mp hi))).1 rfl
  rw [← hA,← card_product]
  symm
  refine card_bij (fun tp _ => tp.1.attach tp.2) (fun tp ht => (ok _ _).mp ht) ?_ ?_
  · rintro ⟨t,p⟩ _ ⟨u,q⟩ _ eq
    exact Prod.ext (attach_inj eq).1 (attach_inj eq).2
  · intro u hu
    obtain ⟨t,p,rfl⟩ := exists_attach u ((mem_marked ..).mp hu h)
    exact ⟨(t,p),(ok ..).mpr hu,rfl⟩

private lemma small_count (hι : Fintype.card ι ≤ 1) (s : Finset ι) :
    #(marked leaves s) = 1 := by
  let t₀ : Tree ι := ⟨fun _ => none,fun _ => 1,fun _ => rfl⟩
  have := Fintype.card_le_one_iff_subsingleton.mp hι
  have uniq (t : Tree ι) : t = t₀ := by
    apply parent_injective
    funext i
    change t.parent i = none
    cases h : t.parent i with
    | none => rfl
    | some j =>
      have a := t.level_step i
      rw [h,level_some,Subsingleton.elim j i] at a
      omega
  have hs : marked leaves s = {t₀} := by
    ext t
    rw [mem_marked,mem_singleton,uniq t]
    simp [leaves,t₀]
  rw [hs,card_singleton]

/-- Prescribing nonroot leaves has the same cost as avoiding their letters
in a word of length one less than the number of nonroot labels. -/
private lemma prescribed_leaves {n : ℕ} (hι : Fintype.card ι = n+1) (s : Finset ι) :
    #(marked leaves s) = (Fintype.card (Option ι) - #s)^n := by
  induction n generalizing ι with
  | zero =>
    rw [small_count (ι := ι) (by omega),pow_zero]
  | succ n ih =>
    have step (a : Finset ι) (ha : a.Nonempty) :
        #(marked leaves a) = (Fintype.card (Option ι) - #a)^(n+1) := by
      obtain ⟨i,hi⟩ := ha
      let e := (Equiv.optionSubtypeNe i).symm
      have e0 : e i = none := Equiv.optionSubtypeNe_symm_self i
      let b := a.map e.toEmbedding
      have hb : none ∈ b := mem_map.mpr ⟨i,hi,e0⟩
      have c : Fintype.card {j : ι // j ≠ i} = n+1 := by
        have u := Fintype.card_congr e
        rw [Fintype.card_option] at u
        omega
      have k : Fintype.card (Option {j : ι // j ≠ i}) - #b.eraseNone =
          Fintype.card (Option ι) - #a := by
        rw [card_eraseNone_of_mem hb,show #b = #a from card_map _,Fintype.card_option,
          Fintype.card_option]
        have a0 := card_pos.mpr (show a.Nonempty from ⟨i,hi⟩)
        omega
      rw [marked_relabel e a, remove_leaf b hb, ih c, k, pow_succ]
    by_cases hs : s.Nonempty
    · exact step s hs
    have h : Fintype.card (Tree ι) = Fintype.card (Fin (n+1) → Option ι) := by
      refine recover leaves unused (leaves_nonempty (by omega)) (unused_nonempty hι) ?_
      intro a ha
      rw [step a ha,words_avoiding]
    rw [not_nonempty_iff_eq_empty.mp hs]
    simpa [marked,Fintype.card_pi_const] using h

end
end MayerRatios.Tree

namespace MayerRatios

open Finset
open scoped Classical
noncomputable section

/-- Number of trees with prescribed root and n further labels, including the empty tree. -/
theorem cayley (ι : Type) [Fintype ι] :
    (∑' _t : Tree ι, (1:ℝ)) * (Fintype.card ι+1:ℝ) =
      (Fintype.card ι+1:ℝ)^Fintype.card ι := by
  rw [tsum_fintype,sum_const,card_univ,nsmul_eq_mul,mul_one]
  cases hι : Fintype.card ι with
  | zero =>
    have h : Fintype.card (Tree ι) = 1 := by
      simpa [Tree.marked] using Tree.small_count (ι := ι) (by omega) ∅
    simp [h]
  | succ n =>
    have h : Fintype.card (Tree ι) = (n+1+1)^n := by
      simpa [Tree.marked,hι] using Tree.prescribed_leaves hι ∅
    rw [h,pow_succ]
    push_cast
    rfl

end
end MayerRatios
