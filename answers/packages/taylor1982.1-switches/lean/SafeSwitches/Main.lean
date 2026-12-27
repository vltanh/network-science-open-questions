module

public import SafeSwitches.Lift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

/-- The prescribed high-degree labels can be removed before a walk is found. See `thm:reduction`. -/
theorem reduction (W : Finset V) (m s : ℕ) (G H : Graph V)
    (hg : Good W (m+2) G) (hh : Good W (m+2) H) (he : Same W G H)
    (hp : Profile W (m+2) s (degree W G))
    (ht : m ≤ (Hubs W s (degree W G)).card) :
    ∃ (R : Finset V) (J K : Graph V), R ⊆ W ∧ R.card + m = W.card ∧
      Good R 2 J ∧ Good R 2 K ∧ Same R J K ∧
      ((∃ n, Route R 2 J K n) → ∃ n, Route W (m+2) G H n) := by
  induction m generalizing W G H with
  | zero =>
    exact ⟨W,G,H,Subset.refl _,rfl,hg,hh,he,fun e => e⟩
  | succ m ih =>
    change Good W (m+2+1) G at hg
    change Good W (m+2+1) H at hh
    change Profile W (m+2+1) s (degree W G) at hp
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Hubs W s (degree W G)).card from by omega)
    have vw := (mem_filter.mp hv).1
    obtain ⟨A,ha⟩ := top_exists hg.1 v W
    obtain ⟨M,p,a⟩ := normalize W (m+2) G v A hg vw ha
    obtain ⟨N,r,b⟩ := normalize W (m+2) H v A hh vw (he.degrees ▸ ha)
    obtain ⟨_,gm,em⟩ := p.spec
    obtain ⟨_,gn,en⟩ := r.spec
    have eq := em.degrees
    have agree := (em.symm.trans (he.trans en)).trim gm.1 gn.1 vw (a.trans b.symm)
    have prof := keep_profile vw (show Profile W (m+2+1) s (degree W M) from eq ▸ hp)
    have enough : m ≤ (Hubs (W.erase v) s (degree (W.erase v) M)).card := by
      have cnt := card_le_card (keep_hubs (G := M) (s := s) vw)
      rw [← eq] at cnt
      have := card_erase_add_one hv
      omega
    obtain ⟨R,J,K,rs,rc,gj,gk,ej,back⟩ :=
      ih (W.erase v) M N ⟨gm.1,gm.2.delete vw⟩ ⟨gn.1,gn.2.delete vw⟩ agree prof enough
    refine ⟨R,J,K,rs.trans (erase_subset _ _),?_,gj,gk,ej,fun path => ?_⟩
    · have := card_erase_add_one vw
      omega
    obtain ⟨n,j⟩ := back path
    have lift := j.lift gm.1 (s := s) (eq ▸ hv) (eq ▸ hp) (Same.refl _ _)
    exact ⟨_, .join (.join p lift) (.back r)⟩

/-- Taylor's two-connected theorem suffices under the degree conditions. See `cor:threshold`. -/
theorem threshold (base : TaylorTwo V) (W : Finset V) (m s : ℕ) (G H : Graph V)
    (hg : Good W (m+2) G) (hh : Good W (m+2) H) (he : Same W G H)
    (hp : Profile W (m+2) s (degree W G))
    (ht : m ≤ (Hubs W s (degree W G)).card) :
    ∃ n, Route W (m+2) G H n := by
  obtain ⟨R,J,K,_,_,gj,gk,ej,back⟩ := reduction W m s G H hg hh he hp ht
  exact back (base R J K gj gk ej)

end SafeSwitches
