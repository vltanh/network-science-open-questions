module

public import SafeSwitches.Peel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}
variable {m n s : ℕ}

theorem Legal.extend (h : Legal A G u v x y) (e : A ⊆ W) : Legal W G u v x y := by
  obtain ⟨ua,va,uv,xm,ym⟩ := h
  obtain ⟨xa,r⟩ := mem_only.mp xm
  obtain ⟨ya,t⟩ := mem_only.mp ym
  exact ⟨e ua,e va,uv,mem_only.mpr ⟨e xa,r⟩,mem_only.mpr ⟨e ya,t⟩⟩

theorem Route.lift (h : Route (W.erase v) q H L n)
    (hs : Simple G) (hv : v ∈ Hubs W s (degree W G))
    (hp : Profile W (q+1) s (degree W G)) (same : Same (W.erase v) G H) :
    Route W (q+1) H L n := by
  have liftEnd (M : Graph V) (g : Good (W.erase v) q M)
      (e : Same (W.erase v) G M) : Good W (q+1) M := by
    have eq := (e.grow hs g.1 (mem_filter.mp hv).1).degrees
    exact ⟨g.1,(peel W q s M v g.1 (eq ▸ hv) (eq ▸ hp)).mpr g.2⟩
  induction h with
  | stay g => exact .stay (liftEnd _ g same)
  | move g l a =>
    exact .move (liftEnd _ g same) (l.extend (erase_subset _ _))
      (liftEnd _ a (same.trans (l.preserves g.1)))
  | back p ih => exact .back (ih (same.trans p.spec.2.2.symm))
  | join p _ i j => exact .join (i same) (j (same.trans p.spec.2.2))

theorem top_subset (d : V → ℕ) (h : m ≤ W.card) :
    ∃ A ⊆ W, A.card = m ∧ ∀ u ∈ W, u ∉ A → ∀ v ∈ A, d u ≤ d v := by
  induction m generalizing W with
  | zero => exact ⟨∅,empty_subset _,card_empty,fun _ _ _ _ a => (notMem_empty _ a).elim⟩
  | succ m ih =>
    obtain ⟨v,hv,hi⟩ := W.exists_max_image d (card_pos.mp (by omega))
    have cv := card_erase_add_one hv
    obtain ⟨A,hw,hc,r⟩ := ih (W := W.erase v) (by omega)
    have va : v ∉ A := fun e => notMem_erase _ _ (hw e)
    refine ⟨insert v A,insert_subset hv (hw.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem va,hc]
    intro u hu hn x hx
    rcases mem_insert.mp hx with e | e
    · exact e.symm ▸ hi _ hu
    obtain ⟨uv,ua⟩ := not_or.mp (fun g => hn (mem_insert.mpr g))
    exact r u (mem_erase.mpr ⟨uv,hu⟩) ua _ e

theorem top_exists (hs : Simple G) (v : V) (W : Finset V) :
    ∃ A, Top W (degree W G) v A := by
  have sub : nbr W G v ⊆ W.erase v := by
    intro a ha
    obtain ⟨hw,e⟩ := mem_nbr.mp ha
    exact mem_erase.mpr ⟨fun j => hs.2 v (j ▸ e),hw⟩
  exact top_subset _ (card_le_card sub)

end SafeSwitches
