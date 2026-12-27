module

public import MatchingRatio.Transport

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {a r : ℝ} {F : Edges V}

omit [Fintype V] in
theorem Pairs.eq (g : Pairs G) (he : E ∈ G) (vx : v ≠ x) (ve : v ∈ E) (xe : x ∈ E) :
    ({v,x} : Finset V) = E :=
  eq_of_subset_of_card_le (insert_subset ve (singleton_subset_iff.mpr xe))
    (by rw [card_pair vx,g _ he])

/-- Every edge of F has height product at least a. -/
structure Strong (G : Edges V) (b : Finset V → ℝ) (F : Edges V) (a : ℝ) : Prop where
  sub : F ⊆ G
  pos : 0 < a
  large : ∀ v x : V, ({v,x} : Finset V) ∈ F → a ≤ height G b v * height G b x

private theorem Model.advance (h : Model G b K) (s : Strong G b F a)
    (e : ({v,x} : Finset V) ∈ F) (hr : 0 ≤ r) (c : Control G b S r) :
    extra G b S v / height G b v * a ≤
      extra G b S x / height G b x * a + (Fintype.card V : ℝ)^2 * r := by
  have p := h.h_pos v
  have q := h.h_pos x
  have z := s.pos
  apply le_of_mul_le_mul_right _ (mul_pos p q)
  calc
    _ = extra G b S v * height G b x * a := by field_simp
    _ ≤ ((Fintype.card V : ℝ)^2 * r + extra G b S x * height G b v) * a :=
      mul_le_mul_of_nonneg_right (h.extra_step (s.sub e) hr c) z.le
    _ ≤ (Fintype.card V : ℝ)^2 * r * (height G b v * height G b x) +
        extra G b S x * height G b v * a := by
      rw [add_mul]
      gcongr
      exact s.large v x e
    _ = _ := by field_simp; ring

theorem Model.propagate (h : Model G b K) (s : Strong G b F a)
    (hr : 0 ≤ r) (c : Control G b S r) (join : v ∈ cluster F u) :
    extra G b S v * height G b u * a ≤ extra G b S u * height G b v * a +
      (Fintype.card V : ℝ)^3 * r * (height G b v * height G b u) := by
  classical
  let f (x : V) := extra G b S x / height G b x * a
  let t := (Fintype.card V : ℝ)^2 * r
  have tn : 0 ≤ t := by unfold t; positivity
  let P := univ.filter fun D : Finset V =>
    u ∈ D ∧ ∀ x ∈ D, f x ≤ f u + (#D : ℝ) * t
  have init : {u} ∈ P := by simp [P,tn]
  obtain ⟨D,hd,mx⟩ := exists_max_image P card ⟨_,init⟩
  obtain ⟨_,du,good⟩ := mem_filter.mp hd
  have cl : Closed F D := by
    intro e he x xe xd y ye
    by_contra yd
    have yx : y ≠ x := fun eq => yd (eq.symm ▸ xd)
    have ed := h.graph.eq (s.sub he) yx ye xe
    have jump : f y ≤ f x + t := h.advance s (ed.symm ▸ he) hr c
    have large : insert y D ∈ P := by
      refine mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem du,?_⟩
      rw [card_insert_of_notMem yd,Nat.cast_add,Nat.cast_one]
      intro z hz
      rcases mem_insert.mp hz with rfl|zd
      · linarith [good x xd]
      linarith [good z zd]
    have bnd := mx _ large
    rw [card_insert_of_notMem yd] at bnd
    omega
  have bound : f v ≤ f u + (Fintype.card V : ℝ) * t := by
    apply (good v (cluster_sub cl du join)).trans
    gcongr
    exact card_le_univ D
  have p := h.h_pos v
  have q := h.h_pos u
  calc
    _ = f v * (height G b v * height G b u) := by unfold f; field_simp
    _ ≤ (f u + (Fintype.card V : ℝ) * t) * (height G b v * height G b u) :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by unfold f t; field_simp

theorem Model.local_bound (h : Model G b K) (s : Strong G b F a) (join : v ∈ cluster F u) :
    C G b u v * a ≤ (Fintype.card V : ℝ)^3 * (height G b u * height G b v) := by
  have c : Control G b {u} (height G b u) := by
    intro y hy
    rw [mem_singleton] at hy
    subst y
    simp [h.unit]
  have t := h.propagate s (h.h_nn _) c join
  rw [h.singleton,h.singleton,h.diag,zero_mul,zero_mul,zero_add] at t
  apply le_of_mul_le_mul_right _ (h.h_pos u)
  linarith

end MatchingRatio
