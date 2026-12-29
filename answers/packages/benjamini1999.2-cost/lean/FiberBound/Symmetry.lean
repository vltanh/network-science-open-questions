module

public import FiberBound.LayerGraph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable {I M : Type} [Group M] (L : I → Finset Q)

variable (ρ : Equiv.Perm Q →* Equiv.Perm I)
variable (hr : ∀ a i, L (ρ a i) = chosen (L i) a)

def rename (a : Equiv.Perm I) : ProductSpace M I →* ProductSpace M I where
  toFun x := fun p => relabel a (x (a.symm p.1,a.symm p.2))
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

include hr in
lemma sees_rot (a : Equiv.Perm Q) (i j k : I) :
    sees L (ρ a i) (ρ a j,ρ a k) ↔ sees L i (j,k) := by
  simp only [sees,EmbeddingLike.apply_eq_iff_eq,hr,disjoint_iff_inter_eq_empty,
    chosen,← map_inter,map_eq_empty]

include hr in
lemma rename_unit (a : Equiv.Perm Q) (i : I) (b : M) :
    rename (ρ a) (unitAt L i b) = unitAt L (ρ a i) b := by
  funext p
  obtain ⟨j,k⟩ := p
  obtain ⟨s,rfl⟩ := (ρ a).surjective j
  obtain ⟨t,rfl⟩ := (ρ a).surjective k
  simp [rename,unitAt,sees_rot L ρ hr]
  split <;> simp

include hr in
lemma rename_mem (a : Equiv.Perm Q) (x : Atlas L M) :
    rename (ρ a) x.val ∈ subgroup L M := by
  refine atlas_induction L x (P := fun y => rename (ρ a) y.val ∈ subgroup L M) ?_ ?_
  · simp
  intro i b y hy
  change rename (ρ a) (unitAt L i b * y.val) ∈ _
  rw [map_mul,rename_unit L ρ hr]
  exact (subgroup L M).mul_mem (stepAt L _ _).property hy

def rotate (hr : ∀ a i, L (ρ a i) = chosen (L i) a)
    (a : Equiv.Perm Q) : Atlas L M →* Atlas L M where
  toFun x := ⟨rename (ρ a) x.val,rename_mem L ρ hr a x⟩
  map_one' := Subtype.ext (map_one (rename (ρ a)))
  map_mul' _ _ := Subtype.ext (map_mul (rename (ρ a)) _ _)

@[simp] lemma rotate_step (a : Equiv.Perm Q) (i : I) (b : M) :
    rotate L ρ hr a (stepAt L i b) = stepAt L (ρ a i) b :=
  Subtype.ext (rename_unit L ρ hr _ _ _)

lemma rotate_prod (a b : Equiv.Perm Q) (x : Atlas L M) :
    rotate L ρ hr (a*b) x = rotate L ρ hr a (rotate L ρ hr b x) := by
  induction x using atlas_induction L with
  | h => simp
  | s i c y ih => simp [ih]

lemma rotate_one (x : Atlas L M) : rotate L ρ hr 1 x = x := by
  induction x using atlas_induction L with
  | h => simp
  | s i c y ih => simp [ih]

def action (M : Type) [Group M] (hr : ∀ a i, L (ρ a i) = chosen (L i) a) :
    Equiv.Perm Q →* MulAut (Atlas L M) where
  toFun a :=
    { toFun := rotate L ρ hr a
      invFun := rotate L ρ hr a⁻¹
      left_inv := fun x => by simp [← rotate_prod,rotate_one]
      right_inv := fun x => by simp [← rotate_prod,rotate_one]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext (rotate_one L ρ hr)
  map_mul' a b := MulEquiv.ext (rotate_prod L ρ hr a b)

abbrev GroupAt (M : Type) [Group M] (hr : ∀ a i, L (ρ a i) = chosen (L i) a) :=
  (Atlas L M) ⋊[action L ρ M hr] Equiv.Perm Q

def frame (M : Type) [Group M] (hr : ∀ a i, L (ρ a i) = chosen (L i) a) :
    GroupAt L ρ M hr ≃ Point L M where
  toFun g := (g.left⁻¹, g.right)
  invFun v := ⟨v.1⁻¹, v.2⟩
  left_inv g := by simp
  right_inv v := by simp

@[simp] lemma frame_one : frame L ρ M hr 1 = (1,1) := by simp [frame]

lemma frame_mul (g t : GroupAt L ρ M hr) : frame L ρ M hr (g*t) =
    (rotate L ρ hr g.right (t.left⁻¹) * g.left⁻¹, g.right * t.right) := by
  change ((g.left * rotate L ρ hr g.right t.left)⁻¹, g.right*t.right) = _
  rw [mul_inv_rev, map_inv]

lemma frame_invariant (J : Finset Q) (g u v : GroupAt L ρ M hr) :
    edge L J (frame L ρ M hr u) (frame L ρ M hr v) →
      edge L J (frame L ρ M hr (g*u)) (frame L ρ M hr (g*v)) := by
  rintro ⟨i,hi,hj,b,hb,h⟩
  change v.left⁻¹ = stepAt L i b * u.left⁻¹ at h
  rw [frame_mul, frame_mul]
  refine ⟨ρ g.right i,?_,?_,b,hb,by simp [h,mul_assoc]⟩
  · change L _ ⊆ chosen J (g.right*u.right)
    rw [hr,choose_product,chosen_sub]; exact hi
  · change L _ ⊆ chosen J (g.right*v.right)
    rw [hr,choose_product,chosen_sub]; exact hj

lemma frame_shift (x : Atlas L M) : ∃ g, move (frame L ρ M hr) g = shift x := by
  let g : GroupAt L ρ M hr := ⟨x⁻¹,1⟩
  refine ⟨g, Equiv.ext fun v => ?_⟩
  obtain ⟨u,rfl⟩ := (frame L ρ M hr).surjective v
  rw [move_apply, Equiv.symm_apply_apply]
  change frame L ρ M hr (g * u) = (u.left⁻¹*x,u.right)
  rw [frame_mul]
  change (rotate L ρ hr (1 : Equiv.Perm Q) u.left⁻¹ * (x⁻¹)⁻¹, 1*u.right) = _
  simp [rotate_one]

include hr in
lemma model [Fintype M] [Fintype Q] [Fintype I] (hm : 1 < Fintype.card M) (J : Finset Q)
    (hL : allLabels L J) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Point L M) (S : Finset G),
      cayley (edge L J) e S ∧ ∀ x : Atlas L M, ∃ g, move e g = shift x := by
  let e := frame L ρ M hr
  let S := (neighbors L J (e 1)).map e.symm.toEmbedding
  have mem : ∀ g : GroupAt L ρ M hr, g ∈ S ↔ edge L J (e 1) (e g) := by
    intro g
    simp [S]
  have adj : ∀ g h : GroupAt L ρ M hr, edge L J (e g) (e h) ↔ g⁻¹ * h ∈ S := by
    intro g h
    rw [mem]
    constructor
    · intro hv
      simpa [e] using frame_invariant L ρ hr J g⁻¹ g h hv
    · intro hv
      simpa [e] using frame_invariant L ρ hr J g 1 (g⁻¹*h) hv
  refine ⟨_,_,e,S,⟨fun h => edge_irrefl _ _ _ ((mem _).mp h), ?_, ?_, adj⟩,frame_shift _ _ hr⟩
  · intro g hg
    simpa using (adj g 1).mp (edge_symm L ((mem _).mp hg))
  · let H := Subgroup.closure (S : Set (GroupAt L ρ M hr))
    apply H.eq_top_iff'.mpr
    intro g
    have hP := connect L J hL hm (fun v => e.symm v ∈ H)
      (by rw [← frame_one L ρ hr,show frame L ρ M hr = e by rfl,Equiv.symm_apply_apply]
          exact H.one_mem)
    have stepP : ∀ v w, edge L J v w → e.symm v ∈ H → e.symm w ∈ H := by
      intro v w hv hH
      have hS : (e.symm v)⁻¹ * e.symm w ∈ S :=
        (adj _ _).mp (by simpa using hv)
      simpa using H.mul_mem hH (Subgroup.subset_closure hS)
    simpa using hP stepP (e g)

end Layer

end FiberBound
