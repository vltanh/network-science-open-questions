module

public import FiberBound.CubicBudget
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

namespace Symmetry

open DihedralGroup Monoid.CoprodI

abbrev D := DihedralGroup 5

def coord : D → Seat
  | r i => ⟨2*i.val,by have := i.val_lt;omega⟩
  | sr i => ⟨2*(-i).val+1,by have := (-i).val_lt;omega⟩

def element (u : Seat) : D :=
  let j : Fin 5 := ⟨u.val/2,by omega⟩
  if u.val%2 = 0 then r j else sr (-j)

def face : D ≃ Seat where
  toFun := coord
  invFun := element
  left_inv := show ∀ x : D, element (coord x) = x by decide
  right_inv := show ∀ u : Seat, coord (element u) = u by decide

def rotate : D → Direction → Direction
  | r i, j => (show Direction from i) + j
  | sr i, j => -(show Direction from i) - j - 1

lemma rotate_mul : ∀ (g h : D) (j : Direction),
    rotate (g*h) j = rotate g (rotate h j) := by decide

lemma rotate_one : ∀ j : Direction, rotate 1 j = j := by decide

lemma rotate_port : ∀ g h : D, port (face (g*h)) = rotate g (port (face h)) := by decide

lemma adjacent : ∀ g h : D, face (g * face.symm (face h+1)) = face (g*h)+1 ∨
    face (g * face.symm (face h+1)) + 1 = face (g*h) := by decide

def relabel (g : D) : TreeNode →* TreeNode :=
  lift (M := fun _ : Direction => Two) (fun i => of (M := fun _ : Direction => Two)
    (i := rotate g i))

@[simp] lemma relabel_step (g : D) (i : Direction) :
    relabel g (step i) = step (rotate g i) := by
  unfold relabel step
  rw [lift_of]

lemma relabel_mul (g h : D) (x : TreeNode) :
    relabel (g*h) x = relabel g (relabel h x) := by
  induction x using base_induction with
  | h => simp
  | s i y ih => simp [ih,rotate_mul]

lemma relabel_id (x : TreeNode) : relabel 1 x = x := by
  induction x using base_induction with
  | h => simp
  | s i y ih => simp [ih,rotate_one]

def permute : D →* MulAut TreeNode where
  toFun g :=
    { toFun := relabel g
      invFun := relabel g⁻¹
      left_inv := fun x => by simp [← relabel_mul,relabel_id]
      right_inv := fun x => by simp [← relabel_mul,relabel_id]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext relabel_id
  map_mul' g h := MulEquiv.ext (relabel_mul g h)

abbrev GroupModel := TreeNode ⋊[permute] D

def chart : GroupModel ≃ Corner where
  toFun g := (g.left⁻¹,face g.right)
  invFun v := ⟨v.1⁻¹,face.symm v.2⟩
  left_inv g := by simp
  right_inv v := by simp

lemma chart_one : chart 1 = (1,0) := by
  change ((1:TreeNode)⁻¹,face 1) = _
  rw [inv_one]
  rfl

lemma chart_mul (g t : GroupModel) : chart (g*t) =
    (relabel g.right (t.left⁻¹) * g.left⁻¹, face (g.right * t.right)) := by
  change ((g.left * relabel g.right t.left)⁻¹, face (g.right*t.right)) = _
  rw [mul_inv_rev,map_inv]


lemma transform (g u v : GroupModel) (h : joined (chart u) (chart v)) :
    joined (chart (g*u)) (chart (g*v)) := by
  rw [chart_mul,chart_mul]
  rcases h with ⟨hx,hs⟩|h
  · left
    change v.left⁻¹ = u.left⁻¹ at hx
    change face v.right = face u.right + 1 ∨ face v.right + 1 = face u.right at hs
    refine ⟨by simp [hx],?_⟩
    rcases hs with he|he
    · have ht := adjacent g.right u.right
      rw [← he,Equiv.symm_apply_apply] at ht
      exact ht
    · have ht := adjacent g.right v.right
      rw [he,Equiv.symm_apply_apply] at ht
      exact ht.elim (fun h => .inr h.symm) (fun h => .inl h.symm)
  · right
    have hx : v.left⁻¹ = step (port (face u.right)) * u.left⁻¹ := congrArg Prod.fst h
    have hy : v.right = u.right := face.injective (congrArg Prod.snd h)
    simp [hx,hy,rotate_port,mul_assoc]

def neigh (v : Corner) : Finset Corner :=
  {(v.1,v.2+1),(v.1,v.2-1),(step (port v.2)*v.1,v.2)}

@[simp] lemma mem_neigh (v w : Corner) : w ∈ neigh v ↔ joined v w := by
  obtain ⟨x,a⟩ := v
  obtain ⟨y,b⟩ := w
  simp only [neigh,mem_insert,mem_singleton,Prod.mk.injEq,joined,eq_sub_iff_add_eq]
  tauto

lemma neigh_card (v : Corner) : #(neigh v) = 3 := by
  have h₁ : ∀ u : Seat, u+1 ≠ u-1 := by decide
  have h₂ := (step_ne v.1 (port v.2)).symm
  simp [neigh,h₁,h₂]

lemma joined_symm {v w : Corner} (h : joined v w) : joined w v := by
  rcases h with ⟨h,h'|h'⟩|rfl
  · exact Or.inl ⟨h.symm,.inr h'.symm⟩
  · exact Or.inl ⟨h.symm,.inl h'.symm⟩
  · right
    simp

lemma joined_irrefl (v : Corner) : ¬ joined v v := by
  have h : ∀ u : Seat, u+1 ≠ u := by decide
  rintro (⟨_,he|he⟩|he)
  · exact h _ he.symm
  · exact h _ he
  · exact step_ne _ _ (congrArg Prod.fst he).symm

lemma connected (P : Corner → Prop) (ho : P (1,0))
    (hs : ∀ v w, joined v w → P v → P w) (v : Corner) : P v := by
  have cycle (x u w) (h : P (x,u)) : P (x,w) :=
    all_steps (P := fun t => P (x,t)) u w h
      (fun t ht => hs (x,t) (x,t+1) (.inl ⟨rfl,.inl rfl⟩) ht)
  obtain ⟨x,w⟩ := v
  suffices ∀ a, P (x,a) by exact this w
  induction x using base_induction with
  | h => exact fun a => cycle _ _ _ ho
  | s i x ih =>
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #(positions i) by rw [two_positions];decide)
    have hi := (mem_filter.mp hu).2
    intro a
    rw [← hi]
    exact cycle _ _ _ (hs _ _ (Or.inr rfl) (ih u))

end Symmetry

open Symmetry

/-- Companion Lemma 12 `lem:decagonModel`.
A dihedral permutation action realizes the decagon graph as a cubic Cayley graph. -/
theorem decagonModel :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Corner) (S : Finset G),
      decagonChart e S ∧ S.card = 3 := by
  let e := Symmetry.chart
  let S := (neigh (e 1)).map e.symm.toEmbedding
  have mem (g : GroupModel) : g ∈ S ↔ joined (e 1) (e g) := by simp [S]
  have adj (g h : GroupModel) : joined (e g) (e h) ↔ g⁻¹ * h ∈ S := by
    rw [mem]
    constructor
    · intro hv
      simpa [e] using transform g⁻¹ g h hv
    · intro hv
      simpa [e] using transform g 1 (g⁻¹*h) hv
  refine ⟨GroupModel,inferInstance,e,S,⟨⟨fun h => joined_irrefl _ ((mem _).mp h),
    ?_,?_,adj⟩,?_⟩,?_⟩
  · intro g hg
    simpa using (adj g 1).mp (joined_symm ((mem _).mp hg))
  · let J := Subgroup.closure (S : Set GroupModel)
    apply J.eq_top_iff'.mpr
    intro g
    have hr : e.symm (1,0) ∈ J := by
      rw [← chart_one,show Symmetry.chart = e from rfl,Equiv.symm_apply_apply]
      exact J.one_mem
    have hs : ∀ v w, joined v w → e.symm v ∈ J → e.symm w ∈ J := by
      intro v w hv hJ
      have hS : (e.symm v)⁻¹ * e.symm w ∈ S := (adj _ _).mp (by simpa using hv)
      simpa using J.mul_mem hJ (Subgroup.subset_closure hS)
    simpa using Symmetry.connected (fun v => e.symm v ∈ J) hr hs (e g)
  · intro x
    let g : GroupModel := ⟨x⁻¹,1⟩
    refine ⟨g,Equiv.ext fun v => ?_⟩
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [move_apply,Equiv.symm_apply_apply]
    change Symmetry.chart (g * u) = (u.left⁻¹*x,face u.right)
    rw [chart_mul]
    change (Symmetry.relabel 1 u.left⁻¹ * (x⁻¹)⁻¹,face (1*u.right)) = _
    simp [Symmetry.relabel_id]
  · simp [S,neigh_card]

end Cubic

end FiberBound
