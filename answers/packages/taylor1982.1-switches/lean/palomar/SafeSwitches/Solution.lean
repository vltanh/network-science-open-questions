module

public import SafeSwitches.Main

public section
open Finset
open SafeSwitches
open scoped Classical

namespace SafeSwitchesChallenge

variable {V : Type} [DecidableEq V]

theorem transfer (W : Finset V) (q : ℕ) (G : Graph V) (u v x : V)
    (hg : Good W (q+1) G) (hu : u ∈ W) (hv : v ∈ W)
    (hx : x ∈ only W G u v) (hd : degree W G u ≤ degree W G v) :
    ∃ y, Legal W G u v x y ∧ Good W (q+1) (swapEdges G u v x y) := by
  exact SafeSwitches.transfer W q G u v x hg hu hv hx hd

theorem normalize (W : Finset V) (q : ℕ) (G : Graph V) (x : V) (A : Finset V)
    (hg : Good W (q+1) G) (hx : x ∈ W) (ha : Top W (degree W G) x A) :
    ∃ H, Route W (q+1) G H (A \ nbr W G x).card ∧ nbr W H x = A := by
  exact SafeSwitches.normalize W q G x A hg hx ha

theorem peel (W : Finset V) (q s : ℕ) (G : Graph V) (v : V)
    (hs : Simple G) (hv : v ∈ Hubs W s (degree W G))
    (hp : Profile W (q+1) s (degree W G)) :
    Strong W (q+1) G ↔ Strong (W.erase v) q G := by
  exact SafeSwitches.peel W q s G v hs hv hp

theorem reduction (W : Finset V) (m s : ℕ) (G H : Graph V)
    (hg : Good W (m+2) G) (hh : Good W (m+2) H) (he : Same W G H)
    (hp : Profile W (m+2) s (degree W G))
    (ht : m ≤ (Hubs W s (degree W G)).card) :
    ∃ (R : Finset V) (J K : Graph V), R ⊆ W ∧ R.card + m = W.card ∧
      Good R 2 J ∧ Good R 2 K ∧ Same R J K ∧
      ((∃ n, Route R 2 J K n) → ∃ n, Route W (m+2) G H n) := by
  exact SafeSwitches.reduction W m s G H hg hh he hp ht

theorem threshold (base : TaylorTwo V) (W : Finset V) (m s : ℕ) (G H : Graph V)
    (hg : Good W (m+2) G) (hh : Good W (m+2) H) (he : Same W G H)
    (hp : Profile W (m+2) s (degree W G))
    (ht : m ≤ (Hubs W s (degree W G)).card) :
    ∃ n, Route W (m+2) G H n := by
  exact SafeSwitches.threshold base W m s G H hg hh he hp ht

end SafeSwitchesChallenge
