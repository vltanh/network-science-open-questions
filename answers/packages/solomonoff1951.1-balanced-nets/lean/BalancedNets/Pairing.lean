module

public import BalancedNets.Bridge
public import BalancedNets.Rectangles
import Mathlib.Tactic.Linarith

/-! Pairwise transfer with the other rows held fixed. -/

@[expose] public section

namespace BalancedNets

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {S T : Finset V} {n k l a b : ℕ}
  {g : Net V} {u v : V}

private noncomputable def bad (g : Net V) (v : V) (T : Finset V)
    (k l : ℕ) (A B : Finset V) : ℝ :=
  bit (Block g v T k l A B)

omit [DecidableEq V] in
private lemma bad_diag (g : Net V) (v : V) (T : Finset V) (k : ℕ) :
    bad g v T k k = box (safe g T k) (safe g T k) := by
  funext A B
  apply congrArg bit
  apply propext
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  exact fun i hi => .inr (Subset.trans h.2 (safe_anti g T hi))

/-- Split according to whether the later row already avoids the next smaller set. -/
private lemma bad_step (g : Net V) (v : V) (T : Finset V) (h : l < k) :
    let U := safe g T k ∩ safe g {v} (k - (l + 1))
    (fun A B => bad g v T k l A B + box U (safe g T (l + 1)) A B) =
    (fun A B => bad g v T k (l + 1) A B + box U (safe g T l) A B) := by
  intro U
  funext A B
  by_cases hb : B ⊆ safe g T (l + 1)
  · have hb' := Subset.trans hb (safe_anti g T (Nat.le_succ l))
    simp only [bad, Block, box, hb, hb']
  · have he : Block g v T k l A B ↔ A ⊆ U ∧ B ⊆ safe g T l := by
      constructor
      · rintro ⟨ha, hb', hbridge⟩
        exact ⟨subset_inter ha ((hbridge (l + 1) h).resolve_right hb), hb'⟩
      · rintro ⟨ha, hb'⟩
        refine ⟨Subset.trans ha inter_subset_left, hb', fun i _ => ?_⟩
        rcases le_or_gt i l with hi | hi
        · exact .inr (Subset.trans hb' (safe_anti g T hi))
        · exact .inl (Subset.trans (Subset.trans ha inter_subset_right)
            (safe_anti g {v} (Nat.sub_le_sub_left hi k)))
    have hn : ¬Block g v T k (l + 1) A B := fun h' => hb h'.2.1
    simp [bad, he, hn, box, hb]

variable (p : Draw V)

private lemma delta_bad (hab : b ≤ a) (g : Net V) (v : V) (T : Finset V) (h : l ≤ k) :
    0 ≤ delta p a b (bad g v T k l) := by
  induction h using Nat.decreasingInduction with
  | self => rw [bad_diag, delta_box p hab, gain_diag]
  | of_succ l hl ih =>
    let U := safe g T k ∩ safe g {v} (k - (l + 1))
    have he := congrArg (delta p a b) (bad_step g v T hl)
    rw [delta_add, delta_add, delta_box p hab, delta_box p hab] at he
    have hm := gain_mono a b (cap_nonneg p U)
      (cap_mono p (Subset.trans inter_subset_left (safe_anti g T hl)))
      (cap_mono p (safe_anti g T (Nat.le_succ l)))
    unfold U at hm
    linarith

/-- Failure given the two extra rows. -/
noncomputable def trial (g : Net V) (u v : V) (S T : Finset V) (n : ℕ)
    (A B : Finset V) : ℝ := miss S T n (join g u v A B)

omit [Fintype V] [DecidableEq V] in
private lemma miss_bit (S T : Finset V) (n : ℕ) (g : Net V) :
    miss S T n g = bit (¬Hit g S T n) := by
  classical
  by_cases h : Hit g S T n <;> simp [h, miss]

private lemma delta_oriented (hab : b ≤ a) (hn : ¬Hit g S T n)
    (h : room g S v n ≤ room g S u n) :
    0 ≤ delta p a b (trial g u v S T n) := by
  have he : trial g u v S T n = bad g v T (room g S u n) (room g S v n) := by
    funext A B
    rw [trial, miss_bit, block_iff hn h, bad]
  rw [he]
  exact delta_bad p hab g v T h

theorem delta_nonneg (hab : b ≤ a) (g : Net V) (u v : V) (S T : Finset V) (n : ℕ) :
    0 ≤ delta p a b (trial g u v S T n) := by
  by_cases h : Hit g S T n
  · obtain ⟨x, hx, y, hy, r⟩ := h
    have he : trial g u v S T n = fun _ _ => 0 := by
      funext A B
      rw [trial, miss_bit]
      exact bit_of_false fun hn => hn ⟨x, hx, y, hy, (r.add v B).add u A⟩
    rw [he, delta_zero]
  rcases le_total (room g S v n) (room g S u n) with he | he
  · exact delta_oriented p hab h he
  · have hs : trial g u v S T n = fun A B => trial g v u S T n B A := by
      funext A B
      rw [trial, trial, join_swap]
    rw [hs, delta_swap]
    exact delta_oriented p hab h he

lemma Route.avoids {x y : V} (r : Route g x y n) (hg : ∀ w, g w ⊆ Tᶜ)
    (hx : x ∉ T) : y ∉ T := by
  induction r with
  | stop => exact hx
  | step h _ ih => exact ih (mem_compl.mp (hg _ h))

private lemma safe_clear (ht : 0 < n) (hg : ∀ w, g w ⊆ Tᶜ) : safe g T n = Tᶜ := by
  ext x
  rw [mem_safe, mem_compl]
  constructor
  · exact fun h hx => h ⟨x, hx, 0, ht, .stop _ _⟩
  · rintro hx ⟨y, hy, _, _, r⟩
    exact r.avoids hg hx hy

private lemma delta_clear_aux (hab : b ≤ a) (hu : u ∈ S) (hv : v ∈ T)
    (hst : Disjoint S T) (ht : 0 < n) (hg : ∀ w, g w ⊆ Tᶜ) :
    delta p a b (trial g u v S T n) = gain a b (cap p Tᶜ) 1 := by
  have hn : ¬Hit g S T n := by
    rintro ⟨x, hx, y, hy, r⟩
    exact r.avoids hg (disjoint_left.mp hst hx) hy
  have he : trial g u v S T n = box Tᶜ univ := by
    funext A B
    rw [trial, miss_bit, target_iff hu hv hn, safe_clear ht hg, box]
    simp
  rw [he, delta_box p hab, cap_univ]

/-- If the fixed rows avoid the target set and the selected rows are at a seed and a
target, only the row at the seed can produce a hit. -/
lemma delta_clear (hab : b ≤ a) (h : u ∈ S ∧ v ∈ T ∨ v ∈ S ∧ u ∈ T)
    (hst : Disjoint S T) (ht : 0 < n) (hg : ∀ w, g w ⊆ Tᶜ) :
    delta p a b (trial g u v S T n) = gain a b (cap p Tᶜ) 1 := by
  rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact delta_clear_aux p hab hu hv hst ht hg
  · have hs : trial g u v S T n = fun A B => trial g v u S T n B A := by
      funext A B
      rw [trial, trial, join_swap]
    rw [hs, delta_swap]
    exact delta_clear_aux p hab hv hu hst ht hg

end BalancedNets
