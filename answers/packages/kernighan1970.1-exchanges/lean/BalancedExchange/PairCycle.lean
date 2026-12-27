module

public import BalancedExchange.Pairs

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q r : ℕ} {x y : PairPlan q r}

theorem pair_distance (big : 2 ≤ q) (bal : Balanced x 2)
    (all : ∀ j, x (inr j) = x (inl (inl (advance q j)))) :
    q ≤ changed (paired r (Equiv.refl (Fin q))) x := by
  let p := paired r (Equiv.refl (Fin q))
  have sub : (univ : Finset (Fin q)).image (inl (β := Fin r)) ⊆
      (univ.filter fun v => p v ≠ x v).image p := by
    intro l hl
    obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    by_cases hi : p (inr i) = x (inr i)
    · have neq : x (inl (inl i)) ≠ x (inr i) := by
        rw [Ne, ← in_block, pair_unique bal (all i)]
        simp [Ne.symm (advance_ne big i)]
      exact mem_image.mpr ⟨inl (inl i), mem_filter.mpr
        ⟨mem_univ _, fun h => neq (h.symm.trans hi)⟩, rfl⟩
    exact mem_image.mpr ⟨inr i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ Sum.inl_injective, card_fin] at le
  exact le

/-- With block size two a forced cyclic matching can involve one old
    block for each available exceptional vertex. See `lem:pair-cycle`. -/
theorem pair_cycle {k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) : FarExample k 2 d := by
  let t := min k d
  let r := k-t
  have big : 3 ≤ t := le_min hk hd
  have two : 2 ≤ t := by omega
  let i : Fin t := ⟨0, by omega⟩
  let p := paired r (Equiv.refl (Fin t))
  let a := paired r (advance t)
  have hp : Balanced p 2 := pair_size r (Equiv.refl (Fin t))
  have ha : Balanced a 2 := pair_size r (advance t)
  let b (x : PairPlan t r) := together x (inr i) (inl (inl (advance t i)))
  have zero : b p = 0 := by simp [b, together, p, paired, Ne.symm (advance_ne two i)]
  have one : b a = 1 := by simp [b, together, a, paired]
  have lam : Hierarchy (∅ : Finset (Finset (PairLeaf t r))) := by simp [Hierarchy]
  have prev (x : PairPlan t r) (_ : Balanced x 2) (_ : violations (pair_ok r) x = 0)
      (_ : b x = 0) : profile ∅ p ≤ profile ∅ x := by simp [profile, energy]
  obtain ⟨w, sym, four, strong, _, exists_better, best⟩ :=
    force_best (b := b) lam (violations_score (pair_ok r)) (score_atom i _)
      (violations_unit _) (fun _ => together_bit ..) hp
      (paired_zero _ _ (fun _ => .inl rfl)) zero prev
      ⟨a, ha, paired_zero _ _ (fun _ => .inr rfl), one⟩
  have size : Fintype.card (Fin t ⊕ Fin r) = k := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have dist (x : PairPlan t r) (bal : Balanced x 2) (lt : cut w x < cut w p) :
      t ≤ changed p x := by
    obtain ⟨_, ok, hit, _⟩ := best x bal lt
    exact pair_distance two bal (pair_follow two bal ok i ((together_iff ..).mp hit))
  refine far_of_symmetric (x := p) size (by simp [t]) sym four strong
    ⟨hp, ?_, exists_better, ?_⟩
  · intro x hx le
    by_contra! lt
    have := dist x hx lt
    omega
  · intro x hx lt
    have bound := dist x hx lt
    have small : changed p x ≤ edits p x := changed_le.trans (min_le_right _ _)
    refine ⟨(best x hx lt).1, ?_, ?_⟩ <;> rw [size] <;> norm_num <;> omega

end BalancedExchange
