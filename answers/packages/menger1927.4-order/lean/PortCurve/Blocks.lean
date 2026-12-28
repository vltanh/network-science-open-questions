module

public import PortCurve.Separation

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


variable {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace A]

def Junction (q : A → Y) : Set Y :=
  {y | ∃ a c : A, a ≠ c ∧ q a = y ∧ q c = y}

def Blocks (D : Diagram A) : Set (Set A) :=
  image2 (fun U V => U ∪ V) (⋃ n, range (D.cell n)) (⋃ n, range (D.cell n))

theorem count_blocks (D : Diagram A) : (Blocks D).Countable := by
  have cnt : (⋃ n, range (D.cell n)).Countable := by
    refine countable_iUnion fun n => ?_
    obtain ⟨t, cover⟩ := isCompact_univ.elim_finite_subcover (D.cell n)
      (fun a => (D.clopen n a).isOpen) (fun x _ => mem_iUnion.mpr ⟨x, D.center n x⟩)
    refine (t.finite_toSet.image (D.cell n)).countable.mono ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨a, at', ax⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨a, at', (D.part n a x ax).symm⟩
  exact cnt.image2 cnt _

omit [CompactSpace A] in
theorem block_open (q : A → Y) (c : IsClosedMap q) {U : Set A} (o : IsOpen U) {p : Y}
    (sur : Surjective q) (all : ∀ x, q x = p → x ∈ U) : q '' U ∈ 𝓝 p := by
  have m : p ∈ (q '' Uᶜ)ᶜ := by
    rintro ⟨x,n,e⟩
    exact n (all x e)
  apply Filter.mem_of_superset ((c _ o.isClosed_compl).isOpen_compl.mem_nhds m)
  intro y h
  obtain ⟨x, rfl⟩ := sur y
  exact ⟨x, by_contra fun n => h ⟨x,n,rfl⟩, rfl⟩

omit [CompactSpace A] in
theorem block_boundary (D : Diagram A) (q : A → Y) (c : IsClosedMap q)
    (sur : Surjective q) (rel : ∀ x y, q x = q y ↔ Related D.touch x y)
    {U : Set A} (o : IsClopen U) :
    frontier (q '' U) ⊆ Junction q ∧ (frontier (q '' U)).encard ≤ (Exits D U).encard := by
  have lift : frontier (q '' U) ⊆ q '' Exits D U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (c _ o.isClosed).frontier_subset hy
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    by_contra! nt
    refine hy.2 (mem_interior_iff_mem_nhds.mpr (block_open q c o.isOpen sur ?_))
    exact fun a e => by_contra fun n => nt a n ((rel _ _).mp e.symm)
  refine ⟨lift.trans ?_, (encard_mono lift).trans (encard_image_le _ _)⟩
  rintro _ ⟨x, ⟨a, y, b, r⟩, rfl⟩
  exact ⟨x, y, (fun e => b (e ▸ a)), rfl, ((rel _ _).mpr r).symm⟩

omit [CompactSpace A] in
theorem selection [T2Space A] (D : Diagram A) {b : ℕ} (hb : 2 ≤ b) (deg : Degrees D b)
    (q : A → Y) (c : Continuous q) (qc : IsClosedMap q) (sur : Surjective q)
    (rel : ∀ x y, q x = q y ↔ Related D.touch x y) (p : Y) (O : Set Y) (h : O ∈ 𝓝 p) :
    ∃ U ∈ Blocks D, q '' U ∈ 𝓝 p ∧ q '' U ⊆ O ∧ frontier (q '' U) ⊆ Junction q ∧
      (frontier (q '' U)).encard ≤ b ∧ (p ∈ Junction q → (frontier (q '' U)).encard ≤ 2) := by
  have mem : ∀ n x y, D.cell n x ∪ D.cell n y ∈ Blocks D :=
    fun n x y => mem_image2_of_mem (mem_iUnion.mpr ⟨n, mem_range_self x⟩)
      (mem_iUnion.mpr ⟨n, mem_range_self y⟩)
  have near : ∀ x, q x = p → ∃ k, D.cell k x ⊆ q ⁻¹' O := by
    intro x e
    exact D.basis x _ (c.continuousAt.preimage_mem_nhds (e.symm ▸ h))
  by_cases pair : p ∈ Junction q
  · obtain ⟨x,y,ne,hx,hy⟩ := pair
    have same := (rel x y).mp (hx.trans hy.symm)
    obtain ⟨i, a⟩ := near x hx
    obtain ⟨j, d⟩ := near y hy
    obtain ⟨k, le, low⟩ := deg.2 x y same ne (max i j)
    have op := (D.clopen k x).union (D.clopen k y)
    have fm := block_boundary D q qc sur rel op
    have l := fm.2.trans low
    refine ⟨_, mem k x y, block_open q qc op.isOpen sur ?_,
      image_subset_iff.mpr (union_subset ((D.less x (le_max_left _ _ |>.trans le)).trans a)
        ((D.less y (le_max_right _ _ |>.trans le)).trans d)), fm.1, l.trans ?_, fun _ => l⟩
    · intro z hz
      rcases (pairing D).2 x y z same ((rel x z).mp (hx.trans hz.symm)) with h | h | h
      · exact (ne h).elim
      · exact Or.inl (h ▸ D.center k x)
      · exact Or.inr (h ▸ D.center k y)
    · exact_mod_cast hb
  · obtain ⟨x, hx⟩ := sur p
    obtain ⟨n, sub⟩ := near x hx
    have op := D.clopen n x
    have fm := block_boundary D q qc sur rel op
    refine ⟨D.cell n x, by simpa using mem n x x, block_open q qc op.isOpen sur ?_,
      image_subset_iff.mpr sub, fm.1, fm.2.trans (deg.1 n x), fun h => (pair h).elim⟩
    intro y hy
    have e : x = y := by_contra fun n => pair ⟨x, y, n, hx, hy⟩
    exact e ▸ D.center n x

end PortCurve
