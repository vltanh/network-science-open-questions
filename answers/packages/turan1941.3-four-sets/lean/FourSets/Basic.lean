module

public import FourSets.Defs

public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

theorem Meets.symm (h : Meets T A) : Meets A T := by
  obtain ⟨x, hx, ha⟩ := h
  exact ⟨x, ha, hx⟩

theorem Meets.mono (h : Meets T A) (hs : T ⊆ S) : Meets S A := by
  obtain ⟨x, hx, ha⟩ := h
  exact ⟨x, hs hx, ha⟩

theorem Meets.left (h : Meets T A) : Meets (T ∪ S) A := h.mono subset_union_left
theorem Meets.right (h : Meets T A) : Meets (S ∪ T) A := h.mono subset_union_right

theorem Meets.weaken (h : Meets T A) (hs : A ⊆ B) : Meets T B :=
  (h.symm.mono hs).symm

theorem meets_of_mem (hx : x ∈ T) (ha : x ∈ A) : Meets T A := ⟨x, hx, ha⟩

theorem Covers.mono (h : Covers T E) (hs : T ⊆ S) : Covers S E :=
  fun _ ha => (h _ ha).mono hs

theorem Covers.union (h : Covers T E) (g : Covers S G) :
    Covers (T ∪ S) (E ∪ G) := by
  intro f hf
  rcases mem_union.mp hf with he|hg
  · exact (h _ he).left
  · exact (g _ hg).right

theorem Uniform.union (h : Uniform V E) (g : Uniform W G) :
    Uniform (V ∪ W) (E ∪ G) := by
  intro f hf
  rcases mem_union.mp hf with he|hg
  · exact ⟨(h _ he).1.trans subset_union_left, (h _ he).2⟩
  · exact ⟨(g _ hg).1.trans subset_union_right, (g _ hg).2⟩

theorem Uniform.separate (h : Uniform V E) (g : Uniform W G) (hd : Disjoint V W) :
    Disjoint E G := by
  refine disjoint_left.mpr fun f he hg => ?_
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #f by rw [(h _ he).2]; decide)
  exact disjoint_left.mp hd ((h _ he).1 hx) ((g _ hg).1 hx)

theorem covers_restrict (h : Uniform V E) (hc : Covers T E) :
    Covers (T ∩ V) E := by
  intro f hf
  obtain ⟨x, hx, hx'⟩ := hc _ hf
  exact ⟨x, mem_inter.mpr ⟨hx, (h _ hf).1 hx'⟩, hx'⟩

theorem transversal_iff (h : Uniform V E) (hk : k ≤ #V) :
    Turan V E k ↔ Large E (#V - k + 1) := by
  constructor
  · intro ht T hc
    by_contra! hs
    have hsize := card_le_card_sdiff_add_card (s := V) (t := T)
    obtain ⟨W, hw, he⟩ := exists_subset_card_eq (show k ≤ #(V \ T) by omega)
    obtain ⟨f, hf, hfw⟩ := ht W (hw.trans sdiff_subset) he
    obtain ⟨x, hx, hxf⟩ := hc _ hf
    exact (mem_sdiff.mp (hw (hfw hxf))).2 hx
  · intro hb W hw he
    by_contra! hn
    have hc : Covers (V \ W) E := by
      intro f hf
      obtain ⟨x, hx, hx'⟩ := not_subset.mp (hn f hf)
      exact ⟨x, mem_sdiff.mpr ⟨(h _ hf).1 hx, hx'⟩, hx⟩
    have := hb _ hc
    have := card_sdiff_add_card_eq_card hw
    omega

@[simp] theorem mem_star {f : Pts} : f ∈ star E x ↔ f ∈ E ∧ x ∈ f :=
  mem_filter

theorem degree_sum (hu : Uniform V E) :
    ∑ x ∈ V, #(star E x) = 4 * #E := by
  simp only [star, card_filter]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl (g := fun _ => 4) ?_) (by simp [Nat.mul_comm])
  intro f hf
  simp [inter_eq_right.mpr (hu _ hf).1, (hu _ hf).2]

theorem Tri.size (c : Tri) : #c.base = 6 := by
  rw [Tri.base, card_union_of_disjoint (disjoint_union_left.mpr ⟨c.pr,c.qr⟩),
    card_union_of_disjoint c.pq, c.hp, c.hq, c.hr]

theorem Tri.uniform (c : Tri) : Uniform c.base c.edges := by
  intro f hf
  have h1 := card_union_of_disjoint c.pq
  have h2 := card_union_of_disjoint c.pr
  have h3 := card_union_of_disjoint c.qr
  have := c.hp; have := c.hq; have := c.hr
  simp only [Tri.edges, mem_insert, mem_singleton] at hf
  unfold Tri.base
  grind

theorem Tri.distinct (c : Tri) :
    c.p ∪ c.q ≠ c.p ∪ c.r ∧ c.p ∪ c.q ≠ c.q ∪ c.r ∧ c.p ∪ c.r ≠ c.q ∪ c.r := by
  have hp := c.hp; have hq := c.hq
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #c.p by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #c.q by omega)
  have hxq := disjoint_left.mp c.pq hx
  have hxr := disjoint_left.mp c.pr hx
  have hyp := disjoint_right.mp c.pq hy
  have hyr := disjoint_left.mp c.qr hy
  have hu := mem_union (a := x) (s := c.p) (t := c.q)
  have hv := mem_union (a := y) (s := c.p) (t := c.q)
  have hw := mem_union (a := x) (s := c.p) (t := c.r)
  grind

theorem Tri.count (c : Tri) : #c.edges = 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := c.distinct
  simp [edges, h₁,h₂,h₃]

theorem Tri.neighborhood (c : Tri) (hz : z ∈ c.base) :
    #(star c.edges z) = 2 ∧
    ∀ y ∈ c.base, ∃ f ∈ c.edges, z ∈ f ∧ y ∈ f := by
  have hp : z ∈ c.p → z ∉ c.q := fun h => disjoint_left.mp c.pq h
  have hq : z ∈ c.p → z ∉ c.r := fun h => disjoint_left.mp c.pr h
  have hr : z ∈ c.q → z ∉ c.r := fun h => disjoint_left.mp c.qr h
  obtain ⟨h₁,h₂,h₃⟩ := c.distinct
  simp only [base, mem_union] at hz
  constructor
  · rcases hz with (hz|hz)|hz
    · simp [star, edges, filter_insert, filter_singleton, hz, hp hz, hq hz, h₁]
    · have h := mt hp (not_not.mpr hz)
      simp [star, edges, filter_insert, filter_singleton, hz, h, hr hz, h₂]
    · have h := mt hq (not_not.mpr hz)
      have h' := mt hr (not_not.mpr hz)
      simp [star, edges, filter_insert, filter_singleton, hz, h, h', h₃]
  · intro y hy
    simp [edges]
    simp only [base, mem_union] at hy
    tauto

theorem Tri.twin (c : Tri) (hz : z ∈ c.base) :
    ∃ y ∈ c.base, y ≠ z ∧ star c.edges y = star c.edges z := by
  have hp := disjoint_left.mp c.pq
  have hq := disjoint_left.mp c.pr
  have hr := disjoint_left.mp c.qr
  have same : ∀ P : Pts, #P = 2 → z ∈ P → ∃ y ∈ P, y ≠ z := by
    intro P hn h
    obtain ⟨a,b,hab,hp'⟩ := card_eq_two.mp hn
    subst P
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨b, by simp, Ne.symm hab⟩
    · exact ⟨a, by simp, hab⟩
  simp only [base, mem_union] at hz ⊢
  rcases hz with (hz|hz)|hz
  · obtain ⟨y,hy,he⟩ := same _ c.hp hz
    refine ⟨y,Or.inl (Or.inl hy),he,?_⟩
    simp [star, edges, filter_insert, filter_singleton,hz,hy,hp hz,hp hy,hq hz,hq hy]
  · obtain ⟨y,hy,he⟩ := same _ c.hq hz
    refine ⟨y,Or.inl (Or.inr hy),he,?_⟩
    simp [star, edges, filter_insert, filter_singleton,hz,hy,disjoint_right.mp c.pq hz,
      disjoint_right.mp c.pq hy,hr hz,hr hy]
  · obtain ⟨y,hy,he⟩ := same _ c.hr hz
    refine ⟨y,Or.inr hy,he,?_⟩
    simp [star, edges, filter_insert, filter_singleton,hz,hy,disjoint_right.mp c.pr hz,
      disjoint_right.mp c.pr hy,disjoint_right.mp c.qr hz,disjoint_right.mp c.qr hy]

theorem Piece.same (h : Piece V E W G) (hx : x ∈ W) : star E x = star G x := by
  ext f
  simp only [mem_star]
  exact ⟨fun ⟨hf,hm⟩ => ⟨(h.2.2 f hf).resolve_right fun hd =>
    disjoint_left.mp hd hm hx,hm⟩, fun ⟨hf,hm⟩ => ⟨h.2.1 hf,hm⟩⟩

end FourSets
