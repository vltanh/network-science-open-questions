module

public import BalancedExchange.Distance

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}
  {p q : Lane n B → Option B}

variable {m : ℕ}

def rotateLabel (n : ℕ) (hm : 2 ≤ m) (t : Fin n) : Fin m :=
  ⟨t.val % m, Nat.mod_lt _ (by omega)⟩

theorem rotate_alt (n : ℕ) (hm : 2 ≤ m) : Alternates (rotateLabel n hm) := by
  intro s t st eq
  have h := congrArg Fin.val eq
  change s.val % m = t.val % m at h
  rw [← st, Nat.add_mod_eq_sub, Nat.mod_eq_of_lt (show 1 < m by omega)] at h
  split at h <;> omega

theorem rotation_size (n : ℕ) (hm : 2 ≤ m) :
    #(univ.image (rotateLabel n hm)) = min n m := by
  rcases le_total n m with le | le
  · have inj : Function.Injective (rotateLabel n hm) := by
      intro s t h
      have e := congrArg Fin.val h
      change s.val % m = t.val % m at e
      rw [Nat.mod_eq_of_lt (s.isLt.trans_le le), Nat.mod_eq_of_lt (t.isLt.trans_le le)] at e
      exact Fin.ext e
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, min_eq_left le]
  · have eq : univ.image (rotateLabel n hm) = univ := by
      apply eq_univ_of_forall
      intro i
      refine mem_image.mpr ⟨⟨i.val, i.isLt.trans_le le⟩, mem_univ _, ?_⟩
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [eq, card_univ, Fintype.card_fin, min_eq_right le]

theorem touched_upper (p q : Lane n B → Option B) (σ : Equiv.Perm (Option B)) :
    #(touched p q σ) ≤ min (Fintype.card B + 1) #(moved p q σ) := by
  refine le_min ?_ (moved_cap p q σ)
  simpa using card_le_univ (touched p q σ)

theorem worst_trade [Nonempty B] (alt : Alternates f) (a : Fin (n-1)) (hr : Reserved q n)
    (better : augmented (stairGraph f a) (incident f a) q <
      augmented (stairGraph f a) (incident f a) initial) :
    augmented (stairGraph f a) (incident f a) initial - augmented (stairGraph f a) (incident f a) q = 1 ∧
      ∀ σ : Equiv.Perm (Option B), n+1 ≤ #(moved initial q σ) ∧
        #(univ.image f) + 1 ≤ #(touched initial q σ) := by
  have fill := (forced (f := f) (a := a) hr).mp (by linarith [stair_difference f a hr])
  exact ⟨(stair_difference f a hr).trans (filled_gain fill),
    fun σ => ⟨distance_lower alt fill σ, touched_lower alt fill σ⟩⟩

end BalancedExchange
