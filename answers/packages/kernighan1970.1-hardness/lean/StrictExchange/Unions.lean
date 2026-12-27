module

public import StrictExchange.Triangle

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X T B : Type}

theorem hub_join {G : SimpleGraph X} {x : X → B} (h : Hubs G x) : Joined G x := by
  intro i
  obtain ⟨u,hu,adj⟩ := h i
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨u,hu⟩,?_⟩
  rintro ⟨v,hv⟩
  by_cases e : v = u
  · subst v
    exact .rfl
  · exact SimpleGraph.Adj.reachable (adj v hv e)

/-- A connected induced subgraph stays connected when each vertex
    is replaced by a connected group and each edge has a bridge
    between its endpoint groups. See `lem:union`. -/
theorem connected_union {G : SimpleGraph X} {L : SimpleGraph (X × T)}
    (groups : Joined L Prod.fst)
    (bridges : ∀ u v, G.Adj u v → ∃ i j, L.Adj (u,i) (v,j))
    (S : Set X) (conn : (G.induce S).Connected) :
    (L.induce {p | p.1 ∈ S}).Connected := by
  let K := L.induce {p | p.1 ∈ S}
  let inc (u : S) (i : T) : {p : X × T | p.1 ∈ S} := ⟨(u.val,i),u.property⟩
  have within (u : S) (i j : T) : K.Reachable (inc u i) (inc u j) := by
    have sub : {p : X × T | p.1 = u.val} ⊆ {p : X × T | p.1 ∈ S} :=
      fun p hp => show p.1 ∈ S from (show p.1 = u.val from hp).symm ▸ u.property
    have path := (groups u.val).preconnected ⟨(u.val,i),rfl⟩ ⟨(u.val,j),rfl⟩
    exact SimpleGraph.Reachable.map (L.induceHomOfLE sub).toHom path
  obtain ⟨u,all⟩ := (SimpleGraph.connected_iff_exists_forall_reachable _).mp conn
  obtain ⟨t⟩ := (groups u.val).nonempty
  let start := inc u t.val.2
  have along (v : S) (path : (G.induce S).Reachable u v) (i : T) :
      K.Reachable start (inc v i) := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at path
    induction path generalizing i with
    | refl => exact within _ _ _
    | @tail a b _ edge ih =>
      obtain ⟨s,t,link⟩ := bridges a.val b.val edge
      exact (ih s).trans ((SimpleGraph.Adj.reachable
        (show K.Adj (inc a s) (inc b t) from link)).trans (within b t i))
  refine (SimpleGraph.connected_iff_exists_forall_reachable K).mpr ⟨start, ?_⟩
  rintro ⟨⟨v,i⟩,h⟩
  exact along ⟨v,h⟩ (all _) i

variable [Fintype X] {G : SimpleGraph X} {τ : Equiv.Perm X}
  {L : SimpleGraph (Fiber X (Option X))}

theorem bridges (sim : Simulation (contactsOf G τ) L) (u v : X) (e : G.Adj u v) :
    ∃ i j, L.Adj (u,i) (v,j) := by
  simpa [contactsOf, sail, e] using sim.contacts (u,some v)

theorem preserved (sim : Simulation (contactsOf G τ) L) (conn : G.Connected) :
    L.Connected := by
  apply (L.induceUnivIso.connected_iff).mp
  exact connected_union sim.groups (bridges sim) Set.univ
    (G.induceUnivIso.connected_iff.mpr conn)

theorem preserve_hubs (sim : Simulation (contactsOf G τ) L) {x : X → B}
    (h : Hubs G x) : Joined L (whole (Option X) x) :=
  fun i => connected_union sim.groups (bridges sim) _ (hub_join h i)

end StrictExchange
end
