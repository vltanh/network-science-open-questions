module

public import DirectedFlips.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedFlips

/-- A successor exchange blocks a return across the old segment, `thm:obstruction`. -/
theorem obstruction {V : Type} (f : V → V) (a b : V) (h : a ≠ b)
    (hr : ∃ i : ℕ, f^[i] b = a) :
    ¬ ∃ j : ℕ, (exchange f a b)^[j] a = b := by
  intro hs
  let g := exchange f a b
  let i := Nat.find hr
  let j := Nat.find hs
  have hi : f^[i] b = a := Nat.find_spec hr
  have hj : g^[j] a = b := Nat.find_spec hs
  have pi : 0 < i := Nat.pos_of_ne_zero fun e => h (by rw [e] at hi; exact hi.symm)
  have pj : 0 < j := Nat.pos_of_ne_zero fun e => h (by rw [e] at hj; exact hj)
  have sync (k : ℕ) (hk : 0 < k) (li : k ≤ i) (lj : k ≤ j) :
      f^[k] b = g^[k] a := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      by_cases h0 : k = 0
      · simp [h0, g, exchange]
      have step := ih (by omega) (by omega) (by omega)
      have h1 : g^[k] a ≠ a := fun e =>
        Nat.find_min hr (show k < i by omega) (step.trans e)
      have h2 : g^[k] a ≠ b := Nat.find_min hs (show k < j by omega)
      rw [step]
      exact (show exchange f a b (g^[k] a) = _ by
        rw [exchange, ite_eq_right h1, ite_eq_right h2]).symm
  rcases le_total i j with l | l
  · have e : g^[i] a = a := (sync i pi le_rfl l).symm.trans hi
    apply Nat.find_min hs (show j-i < j by omega)
    change g^[j-i] a = b
    calc
      _ = g^[j-i] (g^[i] a) := by rw [e]
      _ = b := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel l, hj]
  · have e : f^[j] b = b := (sync j pj l le_rfl).trans hj
    apply Nat.find_min hr (show i-j < i by omega)
    calc
      _ = f^[i-j] (f^[j] b) := by rw [e]
      _ = a := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel l, hi]

/-- An adjacency of the tails preserves weak connectivity, `lem:local`. -/
theorem localConnected {V : Type} (G H : V → V → Prop) (b c x y : V)
    (hg : Connected G) (hp : H b c ∨ H c b)
    (hb : H b y) (hc : H c x)
    (hk : ∀ i j, G i j → H i j ∨ (i = b ∧ j = x) ∨ (i = c ∧ j = y)) :
    Connected H := by
  intro side s
  have pivot : side b = side c := hp.elim (s b c) (fun h => (s c b h).symm)
  apply hg side
  intro i j e
  rcases hk i j e with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact s i j h
  · exact pivot.trans (s _ _ hc)
  · exact pivot.symm.trans (s _ _ hb)

/-- Availability of an arc outside the selected tree, `lem:reserve`. -/
theorem reserve (d m r : ℤ) (hd : 2 ≤ d) (hm : 3 ≤ m)
    (he : d*m ≤ 1+(m-1)+2*(d-1)+r) : 0 < r := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hm)]

/-- Common successors at the odd and even density thresholds, `lem:common`. -/
theorem common {V : Type} [Fintype V] [DecidableEq V] (B C : Finset V)
    (b c : V) (hbc : b ≠ c) (hb : b ∉ B ∪ C) (hc : c ∉ B ∪ C)
    (hd : Fintype.card V ≤ B.card + C.card + 1) :
    (B ∩ C).Nonempty := by
  have s := card_le_univ (insert b (insert c (B ∪ C)))
  rw [card_insert_of_notMem (by simp [hbc, hb]), card_insert_of_notMem hc] at s
  have t := card_union_add_card_inter B C
  exact card_pos.mp (by omega)

/-- An exclusive neighbour avoiding a prescribed vertex, `lem:outside`. -/
theorem outside {V : Type} [DecidableEq V] (B Z : Finset V) (z x b : V)
    (he : B.card = Z.card) (hz : z ∈ B) (hx : x ∈ B) (h : z ≠ x)
    (nz : z ∉ Z) (nx : x ∉ Z) :
    ∃ t ∈ Z, t ∉ B ∧ t ≠ b := by
  have n : ¬ (B \ Z).card ≤ 1 := fun e =>
    h (card_le_one.mp e _ (mem_sdiff.mpr ⟨hz,nz⟩) _ (mem_sdiff.mpr ⟨hx,nx⟩))
  have t := card_sdiff_add_card_inter B Z
  have u := card_sdiff_add_card_inter Z B
  rw [inter_comm Z B] at u
  by_contra m
  have h1 (i) (hi : i ∈ Z \ B) : i = b :=
    by_contra fun e => m ⟨i,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2,e⟩
  have h2 : (Z \ B).card ≤ 1 :=
    card_le_one.mpr fun i hi j hj => (h1 i hi).trans (h1 j hj).symm
  omega

end DirectedFlips
