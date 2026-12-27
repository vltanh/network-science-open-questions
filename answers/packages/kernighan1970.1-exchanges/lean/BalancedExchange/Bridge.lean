module

public import BalancedExchange.Fork

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

theorem Reserved.full (hp : Reserved p n) (i : B) : tally p univ i = n := by
  simp [tally, countAt, hp.2 i]

theorem Reserved.outside (hp : Reserved p n) (sur : tally p T j < tally p T i) :
    tally p (univ \ T) i < tally p (univ \ T) j := by
  have a := hp.full i
  have b := hp.full j
  unfold tally at *
  rw [count_sub p _ (subset_univ T)] at a b
  omega

theorem Shift.stay (h : Shift p q S (some i) (some i)) (good : Equitable p S) :
    Equitable q S := by
  intro c d
  have := good c d
  have left := h c
  have right := h d
  unfold tally at *
  omega

theorem Reserved.transfer (hp : Reserved p n) (hu : p u = none) (hv : p v ≠ none)
    (tr : Trade p q u v) (shift : Shift p q univ (some i) (some i)) : Reserved q n := by
  constructor
  · rw [tr, card_insert_of_notMem (by simp [in_block, hv]),
      card_erase_add_one (in_block.mpr hu)]
    exact hp.1
  · intro j
    have z := shift j
    rw [hp.full] at z
    simp only [tally, countAt, univ_inter] at z
    omega

theorem Shift.cancel (s : Shift p q S (some i) (some j))
    (t : Shift q r S (some j) (some i)) : Shift p r S (some i) (some i) := by
  intro c
  have a := s c
  have b := t c
  omega

theorem paint_trade (tr : Trade p q u v) {x : V} (hx : q x = some j) (i : B) :
    Trade p (paint q x (some i)) u v := by
  unfold Trade
  rw [← tr]
  ext y
  by_cases eq : y = x <;> simp [in_block, paint, eq, hx]

theorem edits_triangle (p q r : V → Option B) : edits p r ≤ edits p q + edits q r := by
  unfold edits
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  grind

/-- Rerooting the hierarchy at a leaf in the two active branches gives
    a single move that cancels the pending transfer. See `lem:bridge`. -/
theorem bridge (lam : Hierarchy L) (hp : Reserved p n) (old : Good L p univ)
    (hu : p u = none) (hv : p v ≠ none) (ut : u ∈ T)
    (cover : ∀ S ∈ L, S ⊆ T ∨ Disjoint S T ∨ T ⊆ S)
    (tr : Trade p q u v) (loc : LocalTo p q T)
    (good : ∀ S ∈ L, ¬ T ⊆ S → Equitable q S)
    (shift : Shift p q T (some i) (some j)) (sur : tally p T j < tally p T i)
    (cap : edits p q ≤ n) :
    ∃ r, Reserved r n ∧ Trade p r u v ∧ Good L r univ ∧ edits p r ≤ n + 1 := by
  obtain ⟨x, hx, px, pos⟩ := surplus (reroot lam u) (hp.outside sur)
  have out := (mem_sdiff.mp hx).2
  have qx : q x = some j := (loc x out).trans px
  have tr' := paint_trade tr qx i
  have total := (shift.enlarge loc (subset_univ T)).cancel (painted (mem_univ x) qx)
  refine ⟨_, hp.transfer hu hv tr' total, tr', ?_,
    (edits_triangle p q _).trans (Nat.add_le_add cap (paint_edits ..))⟩
  intro S hs _
  have flip := mem_image_of_mem (flipAt u) hs
  have even := old S hs (subset_univ _)
  by_cases ts : T ⊆ S
  · have pending := shift.enlarge loc ts
    by_cases xs : x ∈ S
    · exact (pending.cancel (painted xs qx)).stay even
    · rw [flipAt, ite_eq_left (ts ut)] at flip
      have ext := pos _ flip (by grind) (by grind)
      have a := hp.full i
      have b := hp.full j
      have inner : tally p S j < tally p S i := by
        unfold tally at *
        rw [count_sub p _ (subset_univ S)] at a b
        omega
      exact equitable_congr (fun y hy => by simp [paint, show y ≠ x by grind])
        (pending.switch even inner)
  · have prior := good S hs ts
    by_cases xs : x ∈ S
    · have sep : Disjoint S T := by
        rcases cover S hs with st | d | h
        · exact (out (st xs)).elim
        · exact d
        · exact (ts h).elim
      rw [disjoint_left] at sep
      rw [flipAt, ite_eq_right (show u ∉ S by grind)] at flip
      have h := pos S flip (by grind) xs
      have eq : ∀ y ∈ S, q y = p y := fun y hy => loc y (sep hy)
      apply (painted xs qx).switch prior
      unfold tally
      rwa [count_agree eq, count_agree eq]
    · exact equitable_congr (fun y hy => by simp [paint, show y ≠ x by grind]) prior

end BalancedExchange
