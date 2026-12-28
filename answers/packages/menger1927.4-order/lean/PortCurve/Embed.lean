module

public import PortCurve.Host

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


variable {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {D : Diagram A} (F : Drawing D X)

theorem piece_relation (n : ℕ) : IsClosed {p : X × A | p.1 ∈ F.piece n p.2} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x,a⟩ h
  refine ⟨(F.piece n a)ᶜ ×ˢ D.cell n a, ?_,
    (F.closed n a).isOpen_compl.prod (D.clopen n a).isOpen, h, D.center n a⟩
  rintro ⟨y,b⟩ ⟨out, inside⟩ m
  exact out ((F.constant n a b inside) ▸ (show y ∈ F.piece n b from m))

theorem chains [CompactSpace A] (x : X) : ∃ a, ∀ n, x ∈ F.piece n a := by
  let s := fun n => {a | x ∈ F.piece n a}
  have c : ∀ n, IsClosed (s n) := fun n => (piece_relation F n).preimage
    (show Continuous (fun a : A => (x, a)) from continuous_const.prodMk continuous_id)
  have le : ∀ n, s (n+1) ⊆ s n := fun n a h => F.nested n a h
  obtain ⟨a, m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s le (fun n => F.cover n x) (c 0).isCompact c
  have yes := mem_iInter.mp m
  exact ⟨a, yes⟩

/-- A compatible drawing gives a topological embedding into the quotient. See `thm:embed`. -/
theorem embed {A X Y : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] (D : Diagram A)
    (F : Drawing D X) (q : A → Y) (c : Continuous q)
    (rel : ∀ x y, q x = q y ↔ Related D.touch x y) :
    ∃ f : X → Y, IsEmbedding f ∧ ∀ x a, (∀ n, x ∈ F.piece n a) → f x = q a := by
  choose label ok using chains F
  let f := q ∘ label
  have constant : ∀ x a, (∀ n, x ∈ F.piece n a) → f x = q a := fun x a mem =>
    (rel _ _).mpr fun n => F.contact n _ _ ⟨x, ok x n, mem n⟩
  have injective : Injective f := by
    intro x y eq
    by_contra ne
    obtain ⟨U,V,u,v,xu,yv,d⟩ := t2_separation ne
    obtain ⟨i, left⟩ := F.mesh x U (u.mem_nhds xu)
    obtain ⟨j, right⟩ := F.mesh y V (v.mem_nhds yv)
    let k := max i j
    obtain ⟨z, m, n⟩ := F.honest k (label x) (label y) ⟨x, ok x _⟩ ⟨y, ok y _⟩
      ((rel _ _).mp eq _)
    exact disjoint_left.mp d (left _ (le_max_left _ _) _ (ok x _) m)
      (right _ (le_max_right _ _) _ (ok y _) n)
  have cont : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro C g
    let H := (⋂ n, {p : X × A | p.1 ∈ F.piece n p.2}) ∩ ((q ∘ Prod.snd) ⁻¹' C)
    have cl : IsClosed H :=
      (isClosed_iInter (piece_relation F)).inter (g.preimage (c.comp continuous_snd))
    have eq : f ⁻¹' C = Prod.fst '' H := by
      ext x
      constructor
      · intro a
        exact ⟨(x,label x), ⟨mem_iInter.mpr (ok x), a⟩, rfl⟩
      · rintro ⟨⟨y,a⟩, ⟨m, t⟩, e⟩
        change y = x at e
        subst y
        change f x ∈ C
        have yes := mem_iInter.mp m
        rw [constant x a yes]
        exact t
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ cl
  exact ⟨f, (cont.isClosedEmbedding injective).isEmbedding, constant⟩

end PortCurve
