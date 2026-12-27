module

public import BalancedExchange.Departures

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}
  {p q : Lane n B → Option B}

variable {σ : Equiv.Perm (Option B)}

theorem aligned_lower (alt : Alternates f) (fill : Filled f a q) (fix : σ none = none) :
    n+1 ≤ #(moved initial q σ) := by
  choose g layerG labG mvG using fun d : Fin (n-1) =>
    layer_move alt fill (s := before d) (t := afterStep d) rfl σ
  have inj : Function.Injective fun d => some (g d) := by
    intro c d h
    have same := Option.some.inj h
    rcases lt_trichotomy c.val d.val with lt | eq | gt
    · exact (disjoint_left.mp (separate_layers f a c d lt) (layerG c) (same ▸ layerG d)).elim
    · exact Fin.ext eq
    · exact (disjoint_left.mp (separate_layers f a d c gt) (layerG d) (same ▸ layerG c)).elim
  let M := univ.image fun d => some (g d)
  have inside : M ⊆ moved initial q σ := image_subset_iff.mpr fun d _ => mvG d
  have miss : some (Sum.inr a) ∉ M := by
    intro bad
    obtain ⟨d, _, h⟩ := mem_image.mp bad
    have bad := labG d
    rw [Option.some.inj h] at bad
    contradiction
  have last : some (lastLeaf f a) ∉ M := by
    intro bad
    obtain ⟨d, _, h⟩ := mem_image.mp bad
    have hit := (mem_sdiff.mp (layerG d)).1
    rw [Option.some.inj h] at hit
    exact last_out f a _ hit
  have mvA : some (Sum.inr a) ∈ moved initial q σ :=
    moved_some.mpr (fun e => fill.exit (σ.injective (e.symm.trans fix.symm)))
  have mvB : some (lastLeaf f a) ∈ moved initial q σ := by
    rw [moved_some, fill.entry, fix]
    simp [lastLeaf, initial]
  have h := card_le_card (insert_subset mvB (insert_subset mvA inside))
  rw [card_insert_of_notMem (by simp [last, show lastLeaf f a ≠ Sum.inr a by simp [lastLeaf]]),
    card_insert_of_notMem miss, show #M = n-1 by
      unfold M; rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]] at h
  omega

theorem misaligned_lower (alt : Alternates f) (fill : Filled f a q) {i : B}
    (dest : σ none = some i) : n + 1 ≤ #(moved initial q σ) := by
  let J := (univ : Finset (Fin n)).erase (terminal a)
  let g (r : Fin n) := some (Sum.inl (i,r) : Lane n B)
  have inj : Function.Injective g := by intro x y; simp [g]
  have sub : J.image g ⊆ moved initial q σ := by
    apply image_subset_iff.mpr
    intro r hr
    refine moved_some.mpr fun e => fill.other i r (mem_erase.mp hr).1 ?_
    exact σ.injective (e.symm.trans dest.symm)
  have other : ∃ t, f t ≠ i := by
    by_contra! bad
    have h := alt (before a) (afterStep a) rfl
    simp only [bad, ne_eq, not_true_eq_false] at h
  obtain ⟨t, diff⟩ := other
  obtain ⟨x, hx, lab⟩ := every_move alt fill σ t
  have miss : x ∉ J.image g := by
    intro bad
    obtain ⟨r, _, rfl⟩ := mem_image.mp bad
    exact diff (Option.some.inj lab.symm)
  have z : (none : Option (Lane n B)) ∈ moved initial q σ := by
    simp [moved_iff, complete, dest]
  have xz : x ≠ none := by intro h; simp [h, complete] at lab
  have h := card_le_card (insert_subset hx (insert_subset z sub))
  rw [card_insert_of_notMem (by simp [miss, xz]), card_insert_of_notMem (by simp [g]),
    card_image_of_injective _ inj] at h
  have size : #J + 1 = n := by
    unfold J; rw [card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- The number of moves is bounded below for every relabeling,
    including those moving the distinguished vertex. See `lem:distance`. -/
theorem distance_lower (alt : Alternates f) (fill : Filled f a q) (σ : Equiv.Perm (Option B)) :
    n + 1 ≤ #(moved initial q σ) := by
  cases h : σ none with
  | none => exact aligned_lower alt fill h
  | some i => exact misaligned_lower alt fill h

end BalancedExchange
