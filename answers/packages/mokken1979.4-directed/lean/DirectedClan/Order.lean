module

public import DirectedClan.Lower

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedClan

variable {V : Type}

/-- A directed clan is the intersection of the ambient and induced maximal families. See `thm:ordinary`. -/
theorem ordinary {V : Type} {G : V → V → Prop} {S : Set V} {n : ℕ}
    (hn : 0 < n) (hs : S.Nonempty) :
    (Clan G S n n ↔ Clique G S n ∧ Inside G S n) ∧
    (Clan G S n n ↔ Clique G S n ∧ Club G S n) := by
  constructor
  · constructor
    · rintro ⟨_,_,_,ha,hi,hc,_⟩
      exact ⟨⟨ha,hc⟩,hi⟩
    rintro ⟨⟨ha,hc⟩,hi⟩
    exact ⟨hn,le_rfl,hs,ha,hi,hc,fun U hu hb =>
      hc U hu (fun x hx y hy => (hb x hx y hy).liftSet (Set.subset_univ _))⟩
  constructor
  · rintro ⟨_,_,_,ha,hi,hc,hb⟩
    exact ⟨⟨ha,hc⟩,hi,hb⟩
  rintro ⟨⟨ha,hc⟩,hi,hb⟩
  exact ⟨hn,le_rfl,hs,ha,hi,hc,hb⟩

/-- The induced diameter provides an injective sequence of core vertices. See `lem:minimum`. -/
theorem minimum {V : Type} {G : V → V → Prop} {S : Set V} {m n a D : ℕ}
    (h : Profile G S m n a D) :
    ∃ f : Core D → V, Function.Injective f ∧ ∀ i, f i ∈ S := by
  by_cases hD : D = 0
  · obtain ⟨x,hx⟩ := h.1.2.2.1
    exact ⟨fun _ => x,fun i j _ => Fin.ext (by omega),fun _ => hx⟩
  have nh : ¬ Inside G S (D-1) := by
    intro hi
    have := h.2.2.2.2 _ hi
    omega
  unfold Inside at nh
  obtain ⟨x,hx⟩ := not_forall.mp nh
  obtain ⟨hx,h'⟩ := not_imp.mp hx
  obtain ⟨y,hy⟩ := not_forall.mp h'
  obtain ⟨hy,hbad⟩ := not_imp.mp hy
  obtain ⟨f,hf,rfl,rfl,hs⟩ := (h.2.2.1 x hx y hy).traceIn
  have short (i j : Core D) (hij : i.val < j.val) (he : f i.val = f j.val) : False := by
    have f₁ := hf.segment hs (Nat.zero_le i.val) (by omega)
    have f₂ := hf.segment hs (i:=j.val) (j:=D) (by omega) le_rfl
    rw [he] at f₁
    exact hbad ((f₁.trans f₂).pad (by omega))
  refine ⟨fun i => f i.val,?_,fun i => hs _ (by omega)⟩
  intro i j e
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (short i j h e).elim
  · exact Fin.ext h
  exact (short j i h e.symm).elim

end DirectedClan
