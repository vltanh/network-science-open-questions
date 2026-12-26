module

public import Permeability.Observation

public section

open Relation
namespace Permeability

variable {V : Type*} {x : V} {r : V → ℕ} {R S T : V → V → Prop}
    {I K : V → Prop} {M : ℕ}

/-- Before the terminal layer is passed, a horizontal step can be discarded
together with the rest of the walk. -/
theorem near_hits (o : r x = 0) (b : ∀ u v, R u v → r v ≤ r u + 1)
    (layer : ∀ u v, S u v → r u = M) (n : ℕ) (hn : n ≤ M) :
    Hits (addRoutes R S) x r n ↔ Hits R x r n := by
  constructor
  · rintro ⟨y, p, a⟩
    have sub : ReflTransGen R x y ∨ Hits R x r n := by
      clear a
      induction p with
      | refl => exact .inl .refl
      | @tail u v _ e ih =>
        rcases ih with p | h
        · rcases e with e | e
          · exact .inl (p.tail e)
          · exact .inr (intermediate o b p n (by rw [layer u v e]; exact hn))
        · exact .inr h
    exact sub.elim (fun h ↦ ⟨y, h, a⟩) id
  · rintro ⟨y, p, a⟩
    exact ⟨y, ReflTransGen.mono (fun _ _ e ↦ Or.inl e) _ _ p, a⟩

private theorem substitute (hx : ¬ I x)
    (ext : ∀ u v, R u v → (I u → K u) ∧ (I v → K v))
    (loc : ∀ u v, S u v → I u ∧ I v)
    (transfer : ∀ u v, K u → K v → ReflTransGen S u v → ReflTransGen T u v)
    {y : V} (w : ReflTransGen (addRoutes R S) x y) (hy : ¬ I y) :
    ReflTransGen (addRoutes R T) x y := by
  have a : (ReflTransGen (addRoutes R T) x y ∧ (I y → K y)) ∨
      (I y ∧ ∃ z, K z ∧ ReflTransGen (addRoutes R T) x z ∧ ReflTransGen S z y) := by
    clear hy
    induction w with
    | refl => exact .inl ⟨.refl, fun h ↦ (hx h).elim⟩
    | @tail u v _ e ih =>
      rcases e with e | e
      · left
        refine ⟨.tail ?_ (.inl e), (ext _ _ e).2⟩
        rcases ih with ⟨a, _⟩ | ⟨i, z, k, p, b⟩
        · exact a
        · have t := transfer z u k ((ext _ _ e).1 i) b
          exact p.trans (ReflTransGen.mono (fun _ _ e ↦ Or.inr e) _ _ t)
      · right
        refine ⟨(loc _ _ e).2, ?_⟩
        rcases ih with ⟨a, gate⟩ | ⟨_, z, k, p, b⟩
        · exact ⟨u, gate (loc _ _ e).1, a, .tail .refl e⟩
        · exact ⟨z, k, p, b.tail e⟩
  exact (a.resolve_right fun c ↦ hy c.1).1

/-- Beyond the cell, the relation induced on its ports suffices. -/
theorem far_hits (hx : ¬ I x)
    (ext : ∀ u v, R u v → (I u → K u) ∧ (I v → K v))
    (locS : ∀ u v, S u v → I u ∧ I v) (locT : ∀ u v, T u v → I u ∧ I v)
    (transfer : ∀ u v, K u → K v → (ReflTransGen S u v ↔ ReflTransGen T u v))
    (inside : ∀ u, I u → r u ≤ M) (n : ℕ) (hn : M < n) :
    Hits (addRoutes R S) x r n ↔ Hits (addRoutes R T) x r n := by
  constructor
  · rintro ⟨y, p, a⟩
    exact ⟨y, substitute hx ext locS (fun u v i j ↦ (transfer u v i j).mp)
      p (fun i ↦ by have := inside y i; omega), a⟩
  · rintro ⟨y, p, a⟩
    exact ⟨y, substitute hx ext locT (fun u v i j ↦ (transfer u v i j).mpr)
      p (fun i ↦ by have := inside y i; omega), a⟩

private theorem reverse_walk (symm : ∀ u v, S u v → S v u)
    {a b : V} (p : ReflTransGen S a b) : ReflTransGen S b a := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (symm _ _ e)

/-- Relabelling an undirected network by a port swap preserves transfer. -/
theorem reverse_ports (f : V ≃ V) (a b : V) (fa : f a = b) (fb : f b = a)
    (symm : ∀ u v, S u v → S v u) (iso : ∀ u v, S u v ↔ T (f u) (f v))
    (u v : V) (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) :
    ReflTransGen S u v ↔ ReflTransGen T u v := by
  have h : ∀ i j, ReflTransGen S i j ↔ ReflTransGen T (f i) (f j) := by
    intro i j
    constructor
    · exact ReflTransGen.lift f (p := T) (fun i j ↦ (iso i j).mp) i j
    · intro p
      have a' : ∀ i j, T i j → S (f.symm i) (f.symm j) := by
        intro i j t
        rw [iso, f.apply_symm_apply, f.apply_symm_apply]
        exact t
      have w : ReflTransGen S (f.symm (f i)) (f.symm (f j)) :=
        ReflTransGen.lift f.symm (p := S) a' _ _ p
      simpa using w
  have rev : ∀ i j, ReflTransGen S i j ↔ ReflTransGen S j i :=
    fun _ _ ↦ ⟨reverse_walk symm, reverse_walk symm⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact iff_of_true .refl .refl
  · rw [rev, h, fa, fb]
  · rw [rev, h, fa, fb]
  · exact iff_of_true .refl .refl

end Permeability
