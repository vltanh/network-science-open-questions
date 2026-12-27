module

public import BranchOrder.Fans

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


/-- Continuous maps into the color are constant on compact connected sets. -/
theorem rigid {X B : Type} [TopologicalSpace X] [MetricSpace B]
    (small : ∀ S : Set B, IsCompact S → S.Countable) {K : Set X}
    (hc : IsCompact K) (hp : IsPreconnected K) {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    {g : X → B} (cg : Continuous g) : g x = g y := by
  have td := (small _ (hc.image cg)).isTotallyDisconnected
  exact td _ (Subset.refl _) (hp.image g cg.continuousOn)
    (mem_image_of_mem g hx) (mem_image_of_mem g hy)

/-- The first spoke carries the prescribed space. Every other spoke carries a point. -/
abbrev Core (Z : Type) {n : ℕ} : Option (Fin n) → Type
  | none => Z
  | some _ => Unit

abbrev coreMetric (Z : Type) [MetricSpace Z] {n : ℕ} :
    (i : Option (Fin n)) → MetricSpace (Core Z i)
  | none => inferInstanceAs (MetricSpace Z)
  | some _ => inferInstanceAs (MetricSpace Unit)

abbrev corePoint {Z : Type} (z : Z) {n : ℕ} : (i : Option (Fin n)) → Core Z i
  | none => z
  | some _ => ()

/-- Every positive branching order is compatible with a prescribed space of subcontinua at the vertex. See `thm:realize`. -/
theorem realize (Z : Type) [MetricSpace Z] [SecondCountableTopology Z]
    [ConnectedSpace Z] [LocallyConnectedSpace Z] (z : Z) (n : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X), SecondCountableTopology X ∧
      ConnectedSpace X ∧ LocallyConnectedSpace X ∧
      ∃ (p : X) (f : Z → X) (r : X → Z), Profile p (n + 1) ∧ Preserves p z f r ∧
        ∀ k, HasFan p k ↔ HasFan z k := by
  obtain ⟨B, h⟩ := plane
  obtain ⟨nt, con, lc, small⟩ := traces h
  let b := Classical.arbitrary B
  let : ∀ i : Option (Fin n), MetricSpace (Core Z i) := coreMetric Z
  have : ∀ i : Option (Fin n), SecondCountableTopology (Core Z i) := by
    rintro (_ | i)
    · exact inferInstanceAs (SecondCountableTopology Z)
    · exact inferInstanceAs (SecondCountableTopology Unit)
  have : ∀ i : Option (Fin n), ConnectedSpace (Core Z i) := by
    rintro (_ | i)
    · exact inferInstanceAs (ConnectedSpace Z)
    · exact inferInstanceAs (ConnectedSpace Unit)
  have : ∀ i : Option (Fin n), LocallyConnectedSpace (Core Z i) := by
    rintro (_ | i)
    · exact inferInstanceAs (LocallyConnectedSpace Z)
    · exact inferInstanceAs (LocallyConnectedSpace Unit)
  let F (i : Option (Fin n)) := B × B × Core Z i
  let o : ∀ i, F i := fun i => (b, b, corePoint z i)
  have rim (i : Option (Fin n)) : SmallRims (F i) := product_rims B (B × Core Z i)
  obtain ⟨conn, loc, prof⟩ := bouquet_profile o rim
  rw [Fintype.card_option, Fintype.card_fin] at prof
  let f : Z → Bouquet o := fun a => spoke o none (b, b, a)
  let r : Bouquet o → Z := fun x => (coord o none x).2.2
  have inv : LeftInverse r f := by
    intro a
    unfold r f
    rw [coord_spoke]
  have ez : f z = vertex o := spoke_base o none
  have pres : Preserves (vertex o) z f r := by
    refine ⟨(continuous_spoke o none).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)),
      (continuous_coord o none).snd.snd, inv, ez, ?_⟩
    intro K hc hp
    have pair {x y : Bouquet o} (hx : x ∈ K) (hy : y ∈ K) (i : Option (Fin n)) :
        (coord o i x).1 = (coord o i y).1 ∧ (coord o i x).2.1 = (coord o i y).2.1 :=
      ⟨rigid small hc hp hx hy (continuous_coord o i).fst,
        rigid small hc hp hx hy (continuous_coord o i).snd.fst⟩
    constructor
    · intro x hx y hy eq
      apply Subtype.ext
      funext i
      obtain ⟨h1, h2⟩ := pair hx hy i
      refine Prod.ext h1 (Prod.ext h2 ?_)
      cases i
      · exact eq
      · exact Subsingleton.elim (α := Unit) _ _
    · intro base x hx
      refine ⟨r x, Subtype.ext (funext fun i => ?_)⟩
      obtain ⟨h1, h2⟩ := pair base hx i
      change coord o i (spoke o none (b, b, r x)) = coord o i x
      cases i with
      | none =>
        rw [coord_spoke]
        exact Prod.ext h1 (Prod.ext h2 rfl)
      | some i =>
        rw [coord_other o (Option.some_ne_none i)]
        exact Prod.ext h1 (Prod.ext h2 (Subsingleton.elim (α := Unit) _ _))
  exact ⟨Bouquet o, inferInstance, inferInstance, conn, loc, vertex o, f, r, prof,
    pres, fan_equiv pres⟩

/-- A singleton core gives a punctiform space with the prescribed branching order and no arcs. See `cor:negative`. -/
theorem counterexample (n : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X), SecondCountableTopology X ∧
      ConnectedSpace X ∧ LocallyConnectedSpace X ∧ ∃ p : X, Profile p (n + 1) ∧
        (∀ K : Set X, IsCompact K → IsPreconnected K → K.Subsingleton) ∧
        ∀ x : X, ∀ k : ℕ, 0 < k → ¬ HasFan x k := by
  obtain ⟨X, met, sc, con, loc, p, f, r, prof, pres, _⟩ := realize Unit () n
  have sing (K : Set X) (hc : IsCompact K) (hp : IsPreconnected K) : K.Subsingleton := by
    intro x hx y hy
    exact (pres.2.2.2.2 K hc hp).1 hx hy (Subsingleton.elim _ _)
  refine ⟨X, met, sc, con, loc, p, prof, sing, ?_⟩
  rintro x k pos ⟨a, arms, _⟩
  let i : Fin k := ⟨0, pos⟩
  have h := sing _ (isCompact_range (arms i).1) (isPreconnected_range (arms i).1)
  exact zero_ne_one ((arms i).2.1 (h (mem_range_self 0) (mem_range_self 1)))

end BranchOrder
