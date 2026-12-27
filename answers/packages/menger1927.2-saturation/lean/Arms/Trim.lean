module

public import Arms.Gates

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [TopologicalSpace X] {p : X} {V : ℕ → Set X}

def strip (p : X) (a : ∀ j, Gate V j) := insert p (⋃ j, (a j).G)

theorem strip_connected (h : Chain p V) (a : ∀ j, Gate V j) : IsConnected (strip p a) := by
  have c : IsConnected (⋃ j, (a j).G) := by
    refine IsConnected.iUnion_of_chain (fun j => (a j).con) fun j => ?_
    obtain ⟨x, b, d⟩ := h.2.1 (3*j+2)
    rw [show 3*j+2+1 = 3*(j+1) by omega] at d
    exact ⟨x, (a j).last b, (a (j+1)).first d⟩
  refine c.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  refine mem_closure_iff.mpr fun O op pc => ?_
  obtain ⟨n, small⟩ := h.2.2.2 O (op.mem_nhds pc)
  obtain ⟨x, b⟩ := (h.1 (3*n)).2.1.1
  exact ⟨x, small _ (by omega : n ≤ 3*n) b, mem_iUnion.mpr ⟨n, (a n).first b⟩⟩

theorem strip_cuts (h : Chain p V) (a : ∀ j, Gate V j) : Endpoint p (strip p a) := by
  have conn := strip_connected h a
  refine ⟨mem_insert _ _, conn, fun O m => ?_⟩
  obtain ⟨j, small⟩ := h.2.2.2 (interior O) (interior_mem_nhds.mpr m)
  let K := ⋃ k : Fin (3*j+1), closure (V k.val)
  let U := interior O \ K
  have op : IsOpen U := isOpen_interior.sdiff
    (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have pc : p ∈ U := ⟨mem_interior_iff_mem_nhds.mpr m, fun w => by
    obtain ⟨k, t⟩ := mem_iUnion.mp w
    exact (h.1 k).2.2 t⟩
  have old : ∀ k, k ≤ 3*j → closure (V k) ⊆ K := fun k b z t =>
    mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_iff.mpr b⟩, t⟩
  have xm : (a j).x ∈ strip p a := Or.inr (mem_iUnion.mpr ⟨j, (a j).point⟩)
  have out : (a j).x ∉ U := fun b => b.2 (old _ le_rfl (a j).touch)
  refine ⟨U, op, pc, sdiff_subset.trans interior_subset, (a j).x, ?_⟩
  have later : ∀ k, 3*j < k → ∀ z ∈ V k, z ∉ closure (V (3*j)) → z ∈ U := by
    intro k late z zk miss
    refine ⟨small k (by omega) zk, fun w => ?_⟩
    obtain ⟨r, t⟩ := mem_iUnion.mp w
    by_cases e : r.val = 3*j
    · exact miss (e ▸ t)
    · exact disjoint_left.mp (h.2.2.1 r.val k (by omega)) t (subset_closure zk)
  have only : ∀ z ∈ rim (strip p a) U, z = (a j).x := by
    intro z b
    have f := rim_sub _ _ b
    have no : z ∉ U := fun zu => f.2 (op.interior_eq.symm ▸ zu)
    have after : ∀ k, z ∈ V k → 3*j < k := by
      intro k zk
      by_contra! early
      obtain ⟨t, tk, tu⟩ := mem_closure_iff.mp f.1 (V k) (h.1 k).1 zk
      exact tu.2 (old k early (subset_closure tk))
    obtain ⟨i, iz⟩ := mem_iUnion.mp (b.1.1.resolve_left fun e => no
      ((show z = p from e).symm ▸ pc))
    obtain ⟨k, low, high, zk⟩ := (a i).index iz
    have late := after k zk
    by_cases eq : i = j
    · subst i
      rcases (a j).narrow z iz with early | yes | ⟨w, t⟩
      · exact (lt_irrefl _ (after _ early)).elim
      · exact yes
      · exact (no (later k late z zk t)).elim
    exact (no (later k late z zk (fun t => disjoint_left.mp (h.2.2.1 (3*j) k (by omega))
      t (subset_closure zk)))).elim
  obtain ⟨z, zb⟩ := crosses conn.2 (mem_insert _ _) xm pc out
  exact eq_singleton_iff_unique_mem.mpr ⟨only z zb ▸ zb, only⟩

/-- Select an ordinary endpoint inside a shrinking chain of connected open links. See `lem:trim`. -/
theorem trim {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    {p : X} {V : ℕ → Set X} (h : Chain p V) :
    ∃ A ⊆ insert p (⋃ j, V j), Endpoint p A := by
  let a := fun j => Classical.choice (gates h j)
  refine ⟨strip p a, insert_subset_insert (iUnion_subset fun j z m => ?_), strip_cuts h a⟩
  obtain ⟨k, _, _, t⟩ := (a j).index m
  exact mem_iUnion.mpr ⟨k, t⟩

theorem Endpoint.simple [T1Space X] {A : Set X} (h : Endpoint p A) (o : Prop) :
    Simple o p A := by
  refine ⟨h.1, ?_, fun O m => ?_⟩
  · obtain ⟨U, op, pc, _, x, e⟩ := h.2.2 univ Filter.univ_mem
    have b : x ∈ rim A U := e.symm ▸ mem_singleton x
    have ne : p ≠ x := fun v => (rim_sub _ _ b).2
      (op.interior_eq.symm ▸ (v ▸ pc))
    exact ⟨{x}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds ne,
      fun V a s => crosses h.2.1.2 h.1 b.1.1 (mem_of_mem_nhds a.1) (fun t => s t rfl)⟩
  · obtain ⟨U, op, pc, sub, x, e⟩ := h.2.2 O m
    exact ⟨U, ⟨op.mem_nhds pc, fun _ => op⟩, sub, by rw [e]; exact isPreconnected_singleton⟩

/-- Disjoint shrinking chains yield a saturated family for either convention. See `cor:chains`. -/
theorem fromChains {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
    (o : Prop) {n : ℕ} (hn : 2 ≤ n) {V : Fin n → ℕ → Set X}
    (h : ∀ i, Chain p (V i)) (d : ∀ i j, i ≠ j → Disjoint (⋃ k, V i k) (⋃ k, V j k)) :
    ∃ B : Fin n → Set X, Saturated o p B := by
  choose A sub endp using fun i => trim (h i)
  have adm : Family o p A := by
    refine ⟨fun i => (endp i).simple o, ?_⟩
    intro i j ne x a b
    by_contra xp
    exact disjoint_left.mp (d i j ne) ((sub i a).resolve_left xp) ((sub j b).resolve_left xp)
  obtain ⟨B, _, sat⟩ := extend hn adm
  exact ⟨B, sat⟩

end Arms
