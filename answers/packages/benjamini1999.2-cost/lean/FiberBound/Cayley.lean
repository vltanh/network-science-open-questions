module

public import FiberBound.Tree

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open Monoid.CoprodI
variable {H : Type} [Group H]

/-- The action on tree words induced by translation of the labels. -/
def relabel (a : H) : Base H →* Base H :=
  lift (M := fun _ : H => Two) (fun i => of (M := fun _ : H => Two) (i := a*i))

@[simp] lemma relabel_step (a i : H) : relabel a (step i) = step (a*i) := by
  unfold relabel step
  rw [lift_of]

lemma relabel_mul (a b : H) (x : Base H) :
    relabel (a*b) x = relabel a (relabel b x) := by
  induction x using base_induction with
  | h => simp
  | s i y ih => simp [ih, mul_assoc]

lemma relabel_id (x : Base H) : relabel 1 x = x := by
  induction x using base_induction with
  | h => simp
  | s i y ih => simp [ih]

def relabelAut (H : Type) [Group H] : H →* MulAut (Base H) where
  toFun a :=
    { toFun := relabel a
      invFun := relabel a⁻¹
      left_inv := fun x => by simp [← relabel_mul, relabel_id]
      right_inv := fun x => by simp [← relabel_mul, relabel_id]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext relabel_id
  map_mul' a b := MulEquiv.ext (relabel_mul a b)

abbrev Act (H : Type) [Group H] := (Base H) ⋊[relabelAut H] H

def frame (H : Type) [Group H] : Act H ≃ Vertex H where
  toFun g := (g.left⁻¹, g.right)
  invFun v := ⟨v.1⁻¹, v.2⟩
  left_inv g := by simp
  right_inv v := by simp

@[simp] lemma frame_one : frame H 1 = (1,1) := by simp [frame]

lemma frame_mul (g t : Act H) : frame H (g*t) =
    (relabel g.right (t.left⁻¹) * g.left⁻¹, g.right * t.right) := by
  change ((g.left * relabel g.right t.left)⁻¹, g.right*t.right) = _
  rw [mul_inv_rev, map_inv]

lemma frame_invariant (g u v : Act H) :
    linked (frame H u) (frame H v) → linked (frame H (g*u)) (frame H (g*v)) := by
  rintro ⟨i,h,hl,hr⟩
  change v.left⁻¹ = step i * u.left⁻¹ at h
  rw [frame_mul, frame_mul]
  refine ⟨g.right*i, ?_, ?_, ?_⟩
  · simp [h, mul_assoc]
  · exact fun h' => hl (mul_left_cancel h')
  · exact fun h' => hr (mul_left_cancel h')

variable [Fintype H]

def neighbors (v : Vertex H) : Finset (Vertex H) :=
  (((univ.erase v.2) ×ˢ (univ.erase (1 : H)))).image
    (fun p => (step p.1 * v.1, p.1 * p.2))

@[simp] lemma mem_neighbors {u v : Vertex H} : u ∈ neighbors v ↔ linked v u := by
  rw [neighbors]
  constructor
  · intro h
    obtain ⟨⟨i,b⟩,hp,rfl⟩ := mem_image.mp h
    simp at hp
    exact ⟨i,rfl,Ne.symm hp.1,by simpa using hp.2⟩
  · rintro ⟨i,h,hl,hr⟩
    exact mem_image.mpr ⟨(i,i⁻¹*u.2),by simp [Ne.symm hl, inv_mul_eq_one, Ne.symm hr],
      Prod.ext h.symm (by simp)⟩

lemma degree_card (v : Vertex H) (k : ℕ) (hH : Fintype.card H = k+1) :
    (neighbors v).card = k^2 := by
  unfold neighbors
  rw [card_image_of_injective, card_product, card_erase_of_mem (mem_univ _),
    card_erase_of_mem (mem_univ _), card_univ, hH, sq]
  · simp
  · rintro ⟨a,b⟩ ⟨i,j⟩ h
    have ha : a = i := step_injective (mul_right_cancel (congrArg Prod.fst h))
    subst i
    exact Prod.ext rfl (mul_left_cancel (congrArg Prod.snd h))

omit [Group H] in
lemma third_label (h : 2 < Fintype.card H) (a b : H) : ∃ i, a ≠ i ∧ b ≠ i := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset H).card < univ.card from card_le_two.trans_lt (by simpa))
  simp at hi
  exact ⟨i, Ne.symm hi.1, Ne.symm hi.2⟩

lemma connected (h : 2 < Fintype.card H) (P : Vertex H → Prop) (ho : P (1,1))
    (hs : ∀ v w, linked v w → P v → P w) (v : Vertex H) : P v := by
  have fiber : ∀ x a b, P (x,a) → P (x,b) := by
    intro x a b ha
    obtain ⟨i,hi,hb⟩ := third_label h a b
    have he : linked (x,a) (step i*x,a) := ⟨i,rfl,hi,hi⟩
    exact hs _ _ (linked_symm ⟨i,rfl,hb,hi⟩) (hs _ _ he ha)
  obtain ⟨x,b⟩ := v
  suffices ∀ a, P (x,a) by exact this b
  induction x using base_induction with
  | h => exact fun a => fiber _ _ _ ho
  | s i x ih =>
    intro a
    obtain ⟨u,hu⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card H) i
    exact fiber _ u _ (hs _ _ ⟨i,rfl,hu,hu⟩ (ih u))

/-- Lemma 12 `lem:cayleyModel`.
The complement ports admit a Cayley presentation containing the tree shifts. -/
theorem cayleyModel (H : Type) [Group H] [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G),
      presentation e S ∧ S.card = k^2 := by
  let e := frame H
  let S := (neighbors (e 1)).map e.symm.toEmbedding
  have mem : ∀ g : Act H, g ∈ S ↔ linked (e 1) (e g) := by
    intro g
    simp [S]
  have adj : ∀ g h : Act H, linked (e g) (e h) ↔ g⁻¹ * h ∈ S := by
    intro g h
    rw [mem]
    constructor
    · intro hv
      simpa [e] using frame_invariant g⁻¹ g h hv
    · intro hv
      simpa [e] using frame_invariant g 1 (g⁻¹*h) hv
  refine ⟨Act H, inferInstance, e, S,
    ⟨fun h => linked_irrefl _ ((mem _).mp h), ?_, ?_, adj, ?_⟩, ?_⟩
  · intro g hg
    simpa using (adj g 1).mp (linked_symm ((mem _).mp hg))
  · let J := Subgroup.closure (S : Set (Act H))
    apply J.eq_top_iff'.mpr
    intro g
    have hP := connected (show 2 < Fintype.card H by omega)
      (fun v => e.symm v ∈ J) (by rw [← frame_one, show frame H = e by rfl,
         Equiv.symm_apply_apply]; exact J.one_mem)
    have stepP : ∀ v w, linked v w → e.symm v ∈ J → e.symm w ∈ J := by
      intro v w hv hJ
      have hS : (e.symm v)⁻¹ * e.symm w ∈ S :=
        (adj _ _).mp (by simpa using hv)
      simpa using J.mul_mem hJ (Subgroup.subset_closure hS)
    simpa using hP stepP (e g)
  · intro x
    let g : Act H := ⟨x⁻¹,1⟩
    refine ⟨g, Equiv.ext fun v => ?_⟩
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [move_apply, Equiv.symm_apply_apply]
    change frame H (g * u) = (u.left⁻¹*x,u.right)
    rw [frame_mul]
    change (relabel (1 : H) u.left⁻¹ * (x⁻¹)⁻¹, 1*u.right) = _
    simp [relabel_id]
  · unfold S
    rw [card_map]
    exact degree_card _ _ hH

end FiberBound
