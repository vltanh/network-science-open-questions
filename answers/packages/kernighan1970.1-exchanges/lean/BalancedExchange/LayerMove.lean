module

public import BalancedExchange.Permutations

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}
  {p q : Lane n B → Option B}

def Alternates (f : Fin n → B) : Prop := ∀ s t : Fin n, s.val + 1 = t.val → f s ≠ f t

def layer (f : Fin n → B) (a : Fin (n-1)) (s t : Fin n) := stair f a t \ stair f a s

theorem layer_double (alt : Alternates f) (a : Fin (n-1)) (st : s.val+1 = t.val) :
    tally initial (layer f a s t) (f s) = 2 := by
  have e := count_sub initial (some (f s)) (stair_step f a (show s.val ≤ t.val by omega))
  change tally initial (stair f a t) _ =
    tally initial (stair f a s) _ + tally initial (layer f a s t) _ at e
  rw [initial_stair, initial_stair, tick, tick, ite_eq_left rfl, ite_eq_right (Ne.symm (alt s t st))] at e
  omega

theorem layer_empty (alt : Alternates f) (a : Fin (n-1)) (st : s.val+1 = t.val) :
    tally initial (layer f a s t) (f t) = 0 := by
  have e := count_sub initial (some (f t)) (stair_step f a (show s.val ≤ t.val by omega))
  change tally initial (stair f a t) _ =
    tally initial (stair f a s) _ + tally initial (layer f a s t) _ at e
  rw [initial_stair, initial_stair, tick, tick, ite_eq_left rfl, ite_eq_right (alt s t st)] at e
  omega

theorem layer_one (fill : Filled f a q) (st : s.val+1 = t.val) (b : Option B) :
    countAt q (layer f a s t) b ≤ 1 := by
  have e := count_sub q b (stair_step f a (show s.val ≤ t.val by omega))
  cases b with
  | none =>
    have le := count_mono q none (show layer f a s t ⊆ stair f a t from sdiff_subset)
    exact le.trans (le_of_eq_of_le (blank_trade fill.1 t) (by decide))
  | some i =>
    change tally q (stair f a t) _ =
      tally q (stair f a s) _ + countAt q (layer f a s t) _ at e
    rw [fill.2, fill.2] at e
    omega

/-- Each difference layer forces a departure even after renaming
    the final labels. See `lem:layer`. -/
theorem layer_move (alt : Alternates f) (fill : Filled f a q) (st : s.val+1 = t.val)
    (σ : Equiv.Perm (Option B)) :
    ∃ x ∈ layer f a s t, initial x = some (f s) ∧ some x ∈ moved initial q σ := by
  by_contra! stay
  have sub : layer f a s t ∩ block initial (some (f s)) ⊆
      layer f a s t ∩ block q (σ.symm (some (f s))) := by
    intro x hx
    obtain ⟨mem, lab⟩ := mem_inter.mp hx
    have eq := in_block.mp lab
    have same := not_ne_iff.mp (mt moved_some.mpr (stay x mem eq))
    exact mem_inter.mpr ⟨mem, in_block.mpr (by rw [← eq, same, Equiv.symm_apply_apply])⟩
  have le := layer_one fill st (σ.symm (some (f s)))
  have big := layer_double alt a st
  have h := card_le_card sub
  unfold tally countAt at big
  unfold countAt at le
  omega

def before (d : Fin (n-1)) : Fin n := ⟨d.val, by have := d.isLt; omega⟩
def afterStep (d : Fin (n-1)) : Fin n := ⟨d.val+1, by have := d.isLt; omega⟩

theorem separate_layers (f : Fin n → B) (a : Fin (n-1)) (c d : Fin (n-1))
    (lt : c.val < d.val) :
    Disjoint (layer f a (before c) (afterStep c)) (layer f a (before d) (afterStep d)) := by
  have sub := stair_step f a (show (afterStep c).val ≤ (before d).val from lt)
  rw [disjoint_left]
  unfold layer
  grind

end BalancedExchange
