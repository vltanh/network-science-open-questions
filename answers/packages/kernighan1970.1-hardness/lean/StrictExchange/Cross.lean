module

public import StrictExchange.Color

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X P B : Type} {π : Equiv.Perm (X × P)}

variable [Fintype P]

theorem contact (π : Equiv.Perm (X × P)) (a : X × P) :
    (liftGraph π).Adj (linkTip a false) (linkTip (π a) true) := by
  refine .inr (.inr ?_)
  change tile (redirect π (atPort a)) true = _
  rw [redirect_at]
  rfl

theorem cross (π : Equiv.Perm (X × P)) (u : X) (i j : Slot P) (h : ¬terminal i j) :
    (liftGraph π).Adj (u,i,j,false) (u,i,j,true) := by
  refine .inr (.inr ?_)
  change tile (redirect π (u,i,j)) true = _
  rw [redirect_other _ h]
  rfl

theorem group_paths (π : Equiv.Perm (X × P)) (u : X) (D : Site P → Prop)
    (step : ∀ s t, D s → (liftGraph π).Adj (u,s) (u,t) → D t)
    (start : D (spare P,spare P,false)) (s : Site P) : D s := by
  have row (i j r : Slot P) (h : D (i,j,false)) : D (i,r,false) :=
    shift_all (D := fun a => D (i,a,false)) (fun _ hx => step _ _ hx (.inl rfl)) j h r
  have col (j i r : Slot P) (h : D (i,j,true)) : D (r,j,true) :=
    shift_all (D := fun a => D (a,j,true)) (fun _ hx => step _ _ hx (.inl rfl)) i h r
  have V (i j : Slot P) : D (i,j,true) :=
    col j (spare P) i (step _ _ (row _ _ j start) (cross π u _ _ (free_row _)))
  rcases s with ⟨i,j,b⟩
  cases b
  · exact row i (spare P) j (step _ _ (V i _) (cross π u _ _ (free_col _)).symm)
  · exact V i j

theorem group_joined (π : Equiv.Perm (X × P)) : Joined (liftGraph π) Prod.fst := by
  intro u
  let L := (liftGraph π).induce {v | v.1 = u}
  let inc (s : Site P) : {v : Fiber X P | v.1 = u} := ⟨(u,s),rfl⟩
  let start := inc (spare P,spare P,false)
  refine (SimpleGraph.connected_iff_exists_forall_reachable L).mpr ⟨start, ?_⟩
  rintro ⟨⟨v,s⟩,h⟩
  change v = u at h
  subst v
  exact group_paths π u (fun t => L.Reachable start (inc t))
    (fun _ _ path e => path.trans (SimpleGraph.Adj.reachable e)) .rfl s

end StrictExchange
end
