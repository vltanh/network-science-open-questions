module

public import TupleAgreement.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X A B : Type} {m : ℕ}

theorem different (p : Panel X m) : left p ≠ right p :=
  fun h => nomatch p.injective h

theorem separate (p : Panel X m) {r : X} (hr : r ∈ anchors p) :
    r ≠ left p ∧ r ≠ right p := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  constructor <;> intro h <;> have eq := p.injective h <;> cases eq

theorem trit (u : X → A) (p : Panel X m) :
    vote u p = 1 ∨ vote u p = -1 ∨ vote u p = 0 := by
  unfold vote
  induction anchors p with
  | nil => simp [scan]
  | cons r l ih => rw [scan]; split_ifs <;> simp [ih]

theorem reverse (u : X → A) (s t : X) (l : List X) :
    scan u t s l = - scan u s t l := by
  induction l with
  | nil => simp [scan]
  | cons r l h =>
    rw [scan,scan]
    by_cases h1 : u r = u s <;> by_cases h2 : u r = u t <;> simp [h1,h2,h] <;> split <;> simp

theorem congrScan {u : X → A} {v : X → B} (h : same u v) (s t : X) (l : List X) :
    scan u s t l = scan v s t l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [scan, ne_eq, h r s, h r t, ih]

/-- A single anchor gives the signed difference of binary proximities, `lem:triple`. -/
theorem triple {X A : Type} (u : X → A) (p : Panel X 1) :
    vote u p = (if u (anchor p 0) = u (left p) then 1 else 0) -
      (if u (anchor p 0) = u (right p) then 1 else 0) := by
  simp only [vote, anchors, List.ofFn_succ, List.ofFn_zero, scan]
  by_cases h1 : u (anchor p 0) = u (left p) <;>
    by_cases h2 : u (anchor p 0) = u (right p) <;> simp [h1,h2] <;> split <;> norm_num

theorem pairTrit (u : X → A) (v : X → B) (p : Panel X m) :
    signed u v p = 1 ∨ signed u v p = -1 ∨ signed u v p = 0 := by
  unfold signed
  rcases trit u p with h|h|h <;> rcases trit v p with k|k|k <;> norm_num [h,k]

variable [Fintype X]

theorem joint (u : X → A) (v : X → B) (p : Panel X m) :
    p ∈ window m u v .joint ↔ signed u v p ≠ 0 := by
  simp [window, active, signed]

theorem full (m : ℕ) (u : X → A) (v : X → B) (w : Mode) :
    window m u v .joint ⊆ window m u v w := by
  cases w with
  | all => exact subset_univ _
  | first => exact inter_subset_left
  | second => exact inter_subset_right
  | joint => exact Subset.rfl
  | larger => rw [window, window]; split <;> first | exact inter_subset_left | exact inter_subset_right

theorem maxCard (m : ℕ) (u : X → A) (v : X → B) :
    #(window m u v .larger) = max #(active m u) #(active m v) := by
  rw [window]
  split
  next h => exact (max_eq_right h.le).symm
  next h => exact (max_eq_left (le_of_not_gt h)).symm

theorem jointUnion (m : ℕ) (u : X → A) (v : X → B) :
    window m u v .joint = outcome m u v 1 ∪ outcome m u v (-1) := by
  ext p
  rw [joint]
  rcases pairTrit u v p with h|h|h <;> norm_num [outcome,h]

/-- The signed sum and the support of simultaneous decisions, `lem:counts`. -/
theorem counts {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) :
    raw m u v = (#(outcome m u v 1) : ℚ) - #(outcome m u v (-1)) ∧
    #(window m u v .joint) = #(outcome m u v 1) + #(outcome m u v (-1)) := by
  constructor
  · unfold raw outcome
    rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rcases pairTrit u v p with h|h|h <;> norm_num [h]
  · rw [jointUnion, card_union_of_disjoint]
    refine disjoint_left.mpr ?_
    intro p hp hq
    have h := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
    norm_num at h

/-- The probability difference in every nonempty conditioning window, `thm:conditional`. -/
theorem conditional {X A B : Type} [Fintype X] (m : ℕ) (u : X → A) (v : X → B) (w : Mode)
    (h : (window m u v w).Nonempty) :
    let W := window m u v w
    index m u v w = (#(W ∩ outcome m u v 1) : ℚ) / #W -
      (#(W ∩ outcome m u v (-1)) : ℚ) / #W ∧
    -1 ≤ index m u v w ∧ index m u v w ≤ 1 := by
  let a := outcome m u v 1
  let b := outcome m u v (-1)
  let W := window m u v w
  have sub := full m u v w
  rw [jointUnion] at sub
  have ha : a ⊆ W := subset_trans subset_union_left sub
  have hb : b ⊆ W := subset_trans subset_union_right sub
  have hp : (0:ℚ) < #W := by exact_mod_cast card_pos.mpr h
  have hk : (#a:ℚ) + #b ≤ #W := by
    exact_mod_cast ((counts m u v).2 ▸ card_le_card (full m u v w) : #a + #b ≤ #W)
  dsimp only [index]
  rw [(counts m u v).1, inter_eq_right.mpr ha, inter_eq_right.mpr hb]
  refine ⟨sub_div _ _ _, (le_div_iff₀ hp).2 ?_, (div_le_iff₀ hp).2 ?_⟩
  · change -1*(#W:ℚ) ≤ (#a:ℚ) - #b
    linarith only [hk, Nat.cast_nonneg (α:=ℚ) #a]
  · change (#a:ℚ)-#b ≤ 1*(#W:ℚ)
    linarith only [hk, Nat.cast_nonneg (α:=ℚ) #b]

theorem jointRatio {u : X → A} {v : X → B} {σ : ℚ}
    (he : (window m u v .joint).Nonempty)
    (hs : ∀ p ∈ window m u v .joint, signed u v p = σ) :
    index m u v .joint = σ := by
  have hraw : raw m u v = ∑ p ∈ window m u v .joint, signed u v p := by
    symm
    apply sum_subset (subset_univ _)
    intro p _ h
    exact by_contra fun h0 => h ((joint _ _ _).2 h0)
  have hcard : (0:ℚ) < #(window m u v .joint) := by exact_mod_cast card_pos.mpr he
  rw [index,hraw,sum_congr rfl hs,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hcard.ne']

end TupleAgreement
