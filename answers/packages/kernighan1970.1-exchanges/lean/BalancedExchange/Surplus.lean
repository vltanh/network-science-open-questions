module

public import BalancedExchange.Shift

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

def Good (L : Finset (Finset V)) (p : V → Option B) (T : Finset V) : Prop :=
  ∀ S ∈ L, S ⊆ T → Equitable p S

def Quiet (p q : V → Option B) : Prop := ∀ v, q v = none ↔ p v = none

def Same (p q : V → Option B) (u : V) : Prop :=
  ∀ v, v ≠ u → (q v = none ↔ p v = none)

theorem Good.sub (h : Good L p T) (sub : S ⊆ T) : Good L p S :=
  fun A a incl => h A a (incl.trans sub)

theorem getLow [Fintype B] [Nonempty B] (p : V → Option B) (S : Finset V) :
    ∃ i, Low p S i := by
  obtain ⟨i, _, h⟩ := univ.exists_min_image (tally p S) univ_nonempty
  exact ⟨i, fun j => h j (mem_univ _)⟩

theorem getHigh [Fintype B] [Nonempty B] (p : V → Option B) (S : Finset V) :
    ∃ i, High p S i := by
  obtain ⟨i, _, h⟩ := univ.exists_max_image (tally p S) univ_nonempty
  exact ⟨i, fun j => h j (mem_univ _)⟩

theorem leftover (lam : Hierarchy L) (sizes : #W < #U) :
    ∃ u ∈ U, ∀ S ∈ L, u ∈ S → 0 < delta U W S := by
  induction U using Finset.strongInductionOn generalizing W with
  | _ U ih =>
    have u0 : U.Nonempty := card_pos.mp (by omega)
    by_cases v0 : W.Nonempty
    · obtain ⟨x, hx, y, hy, ok⟩ := choose_pair lam u0 v0
      have less : #(W.erase y) < #(U.erase x) := by
        rw [card_erase_of_mem hx, card_erase_of_mem hy]
        have := card_pos.mpr v0
        omega
      obtain ⟨u, hu, pos⟩ := ih _ (erase_ssubset hx) less
      refine ⟨u, erase_subset _ _ hu, fun S hs su => ?_⟩
      have h := pos S hs su
      rw [residual S hx hy] at h
      have b := ok S hs
      unfold Between at b
      omega
    · obtain ⟨u, hu⟩ := u0
      refine ⟨u, hu, fun S hs su => ?_⟩
      have h : (S ∩ U).Nonempty := ⟨u, mem_inter.mpr ⟨su, hu⟩⟩
      simp [delta, not_nonempty_iff_eq_empty.mp v0, card_pos.mpr h]

/-- A recoloring can follow the same strict surplus through every
    affected set inside a region. See `lem:surplus`. -/
theorem surplus (lam : Hierarchy L) (sur : tally p T j < tally p T i) :
    ∃ u ∈ T, p u = some i ∧ ∀ S ∈ L, S ⊆ T → u ∈ S → tally p S j < tally p S i := by
  obtain ⟨u, hu, pos⟩ := leftover (U := T ∩ block p (some i)) (W := T ∩ block p (some j))
    lam (by unfold tally countAt at sur; omega)
  obtain ⟨ut, ui⟩ := mem_inter.mp hu
  refine ⟨u, ut, in_block.mp ui, fun S hs sub su => ?_⟩
  have h := pos S hs su
  rw [delta, ← inter_assoc, ← inter_assoc, inter_eq_left.mpr sub] at h
  unfold tally countAt
  omega

theorem repaint (lam : Hierarchy L) (good : Good L p T) (sur : tally p T j < tally p T i) :
    ∃ q, LocalTo p q T ∧ Quiet p q ∧ Good L q T ∧
      Shift p q T (some i) (some j) ∧ edits p q ≤ 1 := by
  obtain ⟨u, ut, ui, pos⟩ := surplus lam sur
  refine ⟨paint p u (some j), paint_local ut _, ?_, ?_, painted ut ui, paint_edits ..⟩
  · intro x
    by_cases e : x = u <;> simp [paint, e, ui]
  · intro S hs sub
    by_cases hit : u ∈ S
    · exact (painted hit ui).switch (good S hs sub) (pos S hs sub hit)
    · exact equitable_congr (fun x hx => by simp [paint, show x ≠ u by grind]) (good S hs sub)

end BalancedExchange
