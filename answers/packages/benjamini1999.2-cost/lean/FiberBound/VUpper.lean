module

public import FiberBound.VGraft

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Patch

open Virtual.Tree

variable {A H : Type} [Fintype A] [Fintype H] {B : Window A}
  {R : Site A H → Site A H → Prop} {t : ℝ} {U : Dir A → Mask B H → ℝ}

lemma cone_max (h : potential R B t U) (d : Dir A)
    {f : Field B H} (hf : legal f) : cone R t d f ≤ U d (f 1) := by
  suffices ∀ n : ℕ, ∀ d : Dir A, ∀ f : Field B H, legal f →
      (∀ x, route x ≠ some d → n ≤ Virtual.Tree.depth x → f x = (fun _ => false)) →
      cone R t d f ≤ U d (f 1) by
    let T := insert 1 hf.1.toFinset
    obtain ⟨y,_,hy⟩ := exists_max_image T Virtual.Tree.depth (insert_nonempty _ _)
    refine this (Virtual.Tree.depth y + 1) d f hf ?_
    intro x _ hx
    by_contra hn
    exact (hy x (mem_insert_of_mem (hf.1.mem_toFinset.mpr hn))).not_gt hx
  intro n
  induction n with
  | zero =>
    intro d f hf hem
    have hz : cone R t d f = 0 := by
      have g : (fun x => if route x ≠ some d then score R t (f x) else 0) =
          (fun _ => 0) := by
        funext x
        split
        · rename_i h
          rw [hem x h (Nat.zero_le _),empty_score]
        · rfl
      rw [cone,g]
      simp
    rw [hz,hem 1 (by simp) (Nat.zero_le _)]
    exact h.1 _
  | succ n ih =>
    intro d f hf hem
    rw [cone_split R t hf]
    refine le_trans (add_le_add_right (sum_le_sum ?_) _) (h.2.1 d (f 1)
      (fun i => below i f 1) (fun i _ => hf.touch i))
    intro i hi
    rw [ray_below]
    refine ih (back i) (below i f) (hf.below i) ?_
    intro x hx hn
    obtain ⟨hr,hd⟩ := rising x i hx
    exact hem _ (by rw [hr]; simpa using (mem_erase.mp hi).1) (by rw [hd]; omega)

lemma potential_upper (h : potential R B t U) {f : Field B H} (hf : legal f) :
    total R t f ≤ 0 := by
  rw [total_split R t hf]
  refine le_trans (add_le_add_right (sum_le_sum ?_) _)
    (h.2.2 (f 1) (fun i => below i f 1) hf.touch)
  exact fun i _ => (ray_below R t i f).trans_le (cone_max h _ (hf.below i))

end Patch

end Virtual

end FiberBound
