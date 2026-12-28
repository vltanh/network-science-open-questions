module

public import PlexCliques.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PlexCliques

variable {V : Type} {G : SimpleGraph V} {U D : Set V} {r : ℕ}

theorem Palette.of_realized (hr : 0 < r) (h : Realized G U r) :
    G.IsClique U ∧ Palette G U r := by
  obtain ⟨C,m,eq⟩ := h
  have sub (i : Fin r) : U ⊆ C i := fun x e ↦ (eq x).mp e i
  let D := {x | x ∉ U ∧ ∃ i, x ∈ C i}
  have incl : D ⊆ residual G U := by
    rintro x ⟨hx,i,c⟩
    exact ⟨hx,fun hitx ↦ clique_iff.mp (m i).1 x c (hit_mono (sub i) hitx)⟩
  let c : V → Fin r := fun x ↦ if u : x ∈ D then Classical.choose u.2 else ⟨0,hr⟩
  have spec (x : V) (hx : x ∈ D) : x ∈ C (c x) := by
    dsimp only [c]
    rw [dite_eq_left hx]
    exact Classical.choose_spec hx.2
  refine ⟨SimpleGraph.IsClique.subset (sub ⟨0,hr⟩) (m _).1,D,incl,?_,c,?_⟩
  · rintro x ⟨outside,miss⟩
    obtain ⟨i,hi⟩ := not_forall.mp (mt (eq x).mpr outside)
    obtain ⟨y,hy,e⟩ := of_not_not (mt (local_iff.mp (m i) x).mpr hi)
    exact ⟨y,⟨fun v ↦ miss ⟨y,v,e⟩,i,hy⟩,e⟩
  · intro x hx y hy e same
    have hy' := spec y hy
    rw [← same] at hy'
    exact clique_iff.mp (m (c x)).1 x (spec x hx) ⟨y,hy',e⟩

theorem join_color (hu : G.IsClique U) (inc : D ⊆ residual G U)
    {c : V → Fin r} (proper : ∀ x ∈ D, ∀ y ∈ D, Gᶜ.Adj x y → c x ≠ c y)
    (i : Fin r) : G.IsClique (U ∪ {x ∈ D | c x = i}) := by
  apply clique_iff.mpr
  rintro x (xu | ⟨xd,xc⟩) ⟨y,(yu | ⟨yd,yc⟩),e⟩
  · exact clique_iff.mp hu x xu ⟨y,yu,e⟩
  · exact (inc yd).2 ⟨x,xu,e.symm⟩
  · exact (inc xd).2 ⟨y,yu,e⟩
  · exact proper x xd y yd e (xc.trans yc.symm)

theorem Palette.realized [Fintype V] (hr : 0 < r)
    (hu : G.IsClique U) (h : Palette G U r) : Realized G U r := by
  obtain ⟨D,inc,total,c,proper⟩ := h
  choose C m sub using fun i ↦ extend (join_color hu inc proper i)
  have inside (i : Fin r) : U ⊆ C i := fun _ e ↦ sub i (Or.inl e)
  refine ⟨C,m,fun x ↦ ⟨fun hx i ↦ inside i hx,?_⟩⟩
  intro all
  by_contra outside
  let j : Fin r := ⟨0,hr⟩
  have miss : ¬hit G U x := fun e ↦ clique_iff.mp (m j).1 x (all j) (hit_mono (inside j) e)
  obtain ⟨y,hy,e⟩ := total x ⟨outside,miss⟩
  exact clique_iff.mp (m (c y)).1 x (all _) ⟨y,sub _ (Or.inr ⟨hy,rfl⟩),e⟩

/-- **Theorem 7** (`thm:colors`). A prescribed common intersection is equivalent
    to a colorable total dominating set on the remaining common neighbors. -/
theorem colors {V : Type} [Fintype V] (G : SimpleGraph V) (U : Set V)
    {r : ℕ} (hr : 0 < r) :
    Realized G U r ↔ G.IsClique U ∧ Palette G U r := by
  exact ⟨Palette.of_realized hr,fun h ↦ h.2.realized hr h.1⟩

end PlexCliques
