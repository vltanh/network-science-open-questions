module

public import FiberBound.Action
public import FiberBound.Joint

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

/-- Only disjoint labels interact in a coordinate indexed by a distinct pair. -/
def sees (i : I) (p : I × I) : Prop :=
  (p.1 = i ∨ p.2 = i) ∧ (p.1 = p.2 ∨ Disjoint (L p.1) (L p.2))

lemma sees_diag (i j : I) : sees L i (j,j) ↔ j = i := by simp [sees]

lemma shared {i j : I} {p : I × I} (hi : sees L i p) (hj : sees L j p)
    (hne : i ≠ j) : Disjoint (L i) (L j) := by
  obtain ⟨x,y⟩ := p
  simp only [sees] at hi hj
  rcases hi.1 with rfl|rfl <;> rcases hj.1 with rfl|rfl <;> first | contradiction | tauto

abbrev ProductSpace (M I : Type) [Group M] := I × I → Bags M I

def unitAt (i : I) (b : M) : ProductSpace M I :=
  fun p => if sees L i p then hop i b else 1

lemma unit_prod (i : I) (a b : M) : unitAt L i a * unitAt L i b = unitAt L i (a*b) := by
  ext p
  simp only [Pi.mul_apply,unitAt]
  split <;> simp [hop_prod]

@[simp] lemma unit_one (i : I) : unitAt L i (1:M) = 1 := by
  ext p
  simp [unitAt]

lemma unit_inv (i : I) (b : M) : (unitAt L i b)⁻¹ = unitAt L i b⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [unit_prod]; simp)

def subgroup (M : Type) [Group M] :=
  Subgroup.closure {g : ProductSpace M I | ∃ i b, g = unitAt L i b}

abbrev Atlas (M : Type) [Group M] := ↥(subgroup L M)

abbrev Point (M : Type) [Group M] := Atlas L M × Equiv.Perm Q

def stepAt (i : I) (b : M) : Atlas L M :=
  ⟨unitAt L i b,Subgroup.subset_closure ⟨i,b,rfl⟩⟩

lemma step_prod (i : I) (a b : M) :
    stepAt L i a * stepAt L i b = stepAt L i (a*b) := Subtype.ext (unit_prod _ _ _ _)

@[simp] lemma step_one (i : I) : stepAt L i (1:M) = 1 := Subtype.ext (unit_one _ _)

@[simp] lemma step_cancel (i : I) (b : M) (x : Atlas L M) :
    stepAt L i b⁻¹ * (stepAt L i b * x) = x := by rw [← mul_assoc,step_prod]; simp

lemma step_inj (i : I) : Function.Injective (stepAt (M := M) L i) := by
  intro b c h
  have he : unitAt L i b (i,i) = unitAt L i c (i,i) := congrFun (congrArg Subtype.val h) _
  simp [unitAt,sees_diag] at he
  exact hop_inj _ he

lemma step_ne {i : I} {b : M} (h : b ≠ 1) (x : Atlas L M) :
    stepAt L i b * x ≠ x := by
  intro he
  apply h
  exact step_inj L i (by rw [step_one]; exact mul_right_cancel (he.trans (one_mul x).symm))

lemma unique_step {i j : I} {a b : M} (ha : a ≠ 1)
    (he : stepAt L i a = stepAt L j b) : i = j ∧ a = b := by
  by_cases hij : i = j
  · subst j; exact ⟨rfl,step_inj _ _ he⟩
  have h : unitAt L i a (i,i) = unitAt L j b (i,i) := congrFun (congrArg Subtype.val he) _
  simp [unitAt,sees_diag,hij] at h
  exact (ha (hop_inj i (h.trans (hop_one i).symm))).elim

lemma atlas_induction {P : Atlas L M → Prop} (x : Atlas L M)
    (h : P 1) (s : ∀ i b y, P y → P (stepAt L i b * y)) : P x := by
  obtain ⟨x,hx⟩ := x
  refine Subgroup.closure_induction_left (p := fun x hx => P ⟨x,hx⟩) h ?_ ?_ hx
  · rintro _ ⟨i,b,rfl⟩ y hy ih
    exact s i b ⟨y,hy⟩ ih
  · rintro _ ⟨i,b,rfl⟩ y hy ih
    have he : (⟨(unitAt L i b)⁻¹*y, (subgroup L M).mul_mem
      ((subgroup L M).inv_mem (stepAt L i b).property) hy⟩ : Atlas L M) =
        stepAt L i b⁻¹ * ⟨y,hy⟩ := by
      apply Subtype.ext
      change (unitAt L i b)⁻¹*y = unitAt L i b⁻¹*y
      rw [unit_inv]
    exact he.symm ▸ s i b⁻¹ ⟨y,hy⟩ ih

lemma atlas_countable [Fintype M] [Fintype I] : Countable (Atlas L M) := by
  let : Countable (Bags M I) := countable_bags
  unfold Atlas
  infer_instance

def axis (M : Type) [Group M] (z : Q) (p : I × I) : Set (Bags M I) :=
  {g | g = 1 ∨ ∃ i b, z ∈ L i ∧ sees L i p ∧ g = hop i b}

lemma axis_closed (z : Q) (i : I) (hi : z ∈ L i) (b : M) (p : I × I)
    (g : Bags M I) (hg : g ∈ axis L M z p) : unitAt L i b p * g ∈ axis L M z p := by
  unfold unitAt
  split
  · rename_i h
    rcases hg with rfl | ⟨j,c,hj,h',rfl⟩
    · exact Or.inr ⟨i,b,hi,h,mul_one _⟩
    have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (shared L h h' hn) hi hj
    subst j
    exact Or.inr ⟨i,b*c,hi,h,hop_prod _ _ _⟩
  · simpa using hg

variable [Fintype I]

def active (x : Atlas L M) := univ.filter fun i =>
  ∀ p, sees L i p → prior (x.val p) = some i

lemma active_pair (x : Atlas L M) {i j : I} (hi : i ∈ active L x) (hj : j ∈ active L x)
    (hne : i ≠ j) : ¬ Disjoint (L i) (L j) := by
  intro hd
  have hi' := (mem_filter.mp hi).2 (i,j) ⟨Or.inl rfl,Or.inr hd⟩
  have hj' := (mem_filter.mp hj).2 (i,j) ⟨Or.inr rfl,Or.inr hd⟩
  exact hne (Option.some.inj (hi'.symm.trans hj'))

variable [Fintype M]

lemma inactive_bound (x : Atlas L M) (i : I) :
    ((nonid M).filter fun b => i ∉ active L (stepAt L i b*x)).card ≤ Fintype.card (I × I) := by
  let A (p : I × I) := (nonid M).filter fun b => prior (hop i b * x.val p) ≠ some i
  have ha (p : I × I) (_ : p ∈ univ) : (A p).card ≤ 1 :=
    card_le_one.mpr fun _ hb _ hc => unique_parent (mem_filter.mp hb).2 (mem_filter.mp hc).2
  have he := card_biUnion_le_card_mul univ A 1 ha
  rw [card_univ,mul_one] at he
  refine le_trans (card_le_card fun b hb => ?_) he
  obtain ⟨hb,h⟩ := mem_filter.mp hb
  simp only [active,mem_filter,mem_univ,true_and] at h
  push Not at h
  obtain ⟨p,hp,h⟩ := h
  refine mem_biUnion.mpr ⟨p,mem_univ _,mem_filter.mpr ⟨hb,?_⟩⟩
  change prior (unitAt L i b p * x.val p) ≠ some i at h
  simpa only [unitAt,hp,ite_true] using h

lemma block (M : Type) [Group M] [Fintype M] (z : Q) :
    ∃ A : Finset (Atlas L M), A.Nonempty ∧
      ∀ x ∈ A, ∀ i, z ∈ L i → ∀ b, stepAt L i b*x ∈ A := by
  have hf (p : I × I) : (axis L M z p).Finite := by
    refine ((Set.finite_range (fun u : I × M => hop u.1 u.2)).insert 1).subset ?_
    rintro g (rfl|⟨i,b,_,_,rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨(i,b),rfl⟩
  have ha : {x : Atlas L M | ∀ p, x.val p ∈ axis L M z p}.Finite :=
    (Set.Finite.pi' hf).preimage (f := Subtype.val) Subtype.val_injective.injOn
  refine ⟨ha.toFinset,⟨1,ha.mem_toFinset.mpr (fun _ => Or.inl rfl)⟩,?_⟩
  intro x hx i hi b
  exact ha.mem_toFinset.mpr fun p => axis_closed L z i hi b p _ (ha.mem_toFinset.mp hx p)

end Layer

end FiberBound
