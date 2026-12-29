module

public import FiberBound.VViews

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Patch

open Virtual.Tree

variable {A H : Type} {B : Window A}

def below (i : Dir A) (f : Field B H) : Field B H :=
  fun x => f (x * letter i)

lemma legal.below {f : Field B H} (hf : legal f) (i : Dir A) :
    legal (Patch.below i f) := by
  refine ⟨hf.1.preimage (f := fun x => x * letter i)
    (fun _ _ _ _ h => mul_right_cancel h),fun x d => ?_⟩
  unfold Patch.below
  rw [mul_assoc]
  exact hf.2 _ _

lemma legal.touch {f : Field B H} (hf : legal f) (i : Dir A) :
    agree i (f 1) (Patch.below i f 1) := by
  simpa [Patch.below] using hf.2 1 i

/-- Glue a prescribed top state to a family of child configurations. -/
def graft (s : Mask B H) (g : Dir A → Field B H) : Field B H :=
  fun x => match route x with
  | none => s
  | some i => g i (x * letter (back i))

@[simp] lemma graft_root (s : Mask B H) (g : Dir A → Field B H) :
    graft s g 1 = s := by simp [graft]

@[simp] lemma graft_letter (s : Mask B H) (g : Dir A → Field B H) (i : Dir A) :
    graft s g (letter i) = g i 1 := by simp [graft]

variable [Fintype A]

lemma graft_legal (s : Mask B H) (g : Dir A → Field B H)
    (hg : ∀ i, legal (g i)) (ha : ∀ i, agree i s (g i 1)) : legal (graft s g) := by
  constructor
  · let U (i : Dir A) := {x : FreeGroup A | g i (x * letter (back i)) ≠ (fun _ => false)}
    have hU (i) : (U i).Finite := ((hg i).below (back i)).1
    refine ((Set.finite_iUnion hU).insert 1).subset ?_
    intro x hx
    change graft s g x ≠ _ at hx
    rcases h : route x with _ | i
    · exact Set.mem_insert_iff.mpr (.inl (route_none.mp h))
    · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,by simpa [U,graft,h] using hx⟩)
  · intro x d
    by_cases hx : x = 1
    · subst x
      simpa using ha d
    by_cases hy : letter d * x = 1
    · have hx' : x = letter (back d) := by
        rw [← inv_letter]
        exact eq_inv_of_mul_eq_one_right hy
      rw [hy,hx',graft_letter,graft_root]
      simpa only [twice] using symmetric (ha (back d))
    rw [graft,graft,adjacent _ _ hx hy]
    rcases h : route x with _ | i
    · exact (hx (route_none.mp h)).elim
    · simp only [mul_assoc]
      exact (hg i).2 _ d

variable [Fintype H] (R : Site A H → Site A H → Prop) (t : ℝ)

omit [Fintype A] in
@[simp] lemma empty_score : score R t (B := B) (fun _ => false) = 0 := by
  simp [score,edges,volume]

def ray (i : Dir A) (f : Field B H) : ℝ :=
  ∑ᶠ x, if route x = some i then score R t (f x) else 0

def cone (d : Dir A) (f : Field B H) : ℝ :=
  ∑ᶠ x, if route x ≠ some d then score R t (f x) else 0

def total (f : Field B H) : ℝ := ∑ᶠ x, score R t (f x)

omit [Fintype A] in
lemma ray_below (i : Dir A) (f : Field B H) :
    ray R t i f = cone R t (back i) (below i f) := by
  symm
  refine finsum_eq_of_bijective _ (Equiv.mulRight (letter i)).bijective (fun x => ?_)
  dsimp only [Equiv.coe_mulRight,below]
  simp only [branch]

omit [Fintype A] in
lemma graft_ray (s : Mask B H) (g : Dir A → Field B H) (i : Dir A) :
    ray R t i (graft s g) = cone R t (back i) (g i) := by
  rw [ray_below]
  apply finsum_congr
  intro x
  by_cases h : route x ≠ some (back i)
  · have e := (rising x i h).1
    simp [below,graft,e,mul_assoc]
  · simp [h]


omit [Fintype A] in
lemma support {f : Field B H} (hf : legal f) (P : FreeGroup A → Prop)
    [DecidablePred P] :
    Function.HasFiniteSupport (fun x => if P x then score R t (f x) else 0) := by
  apply hf.1.subset
  intro x hx
  change f x ≠ _
  intro he
  apply hx
  simp [he]

omit [Fintype A] in
lemma fuse {f : Field B H} (hf : legal f) (i : Dir A) :
    cone R t i f + ray R t i f = total R t f := by
  unfold cone ray
  rw [← finsum_add_distrib (support R t hf _) (support R t hf _)]
  apply finsum_congr
  intro x
  by_cases h : route x = some i <;> simp [h]

lemma total_split {f : Field B H} (hf : legal f) :
    total R t f = score R t (f 1) + ∑ i, ray R t i f := by
  let r := fun (x : FreeGroup A) (i : Dir A) =>
    if route x = some i then score R t (f x) else 0
  let b := fun (x : FreeGroup A) => if x = 1 then score R t (f x) else 0
  have hb : Function.HasFiniteSupport b := support R t hf _
  have hr : Function.HasFiniteSupport (fun x => ∑ i, r x i) := by
    apply hf.1.subset
    intro x hx
    change f x ≠ _
    intro he
    apply hx
    simp [r,he]
  have he : (∑ᶠ x, b x) = score R t (f 1) := by
    rw [finsum_eq_single b 1 (fun x hx => by simp [b,hx])]
    simp [b]
  unfold ray
  rw [← he,←finsum_sum_comm univ r (fun _ _ => support R t hf _),
    ← finsum_add_distrib hb hr]
  apply finsum_congr
  intro x
  by_cases hx : x = 1
  · simp [hx,b,r]
  · rcases h : route x with _ | i
    · exact (hx (route_none.mp h)).elim
    · simp [b,hx,r,h]

lemma cone_split {f : Field B H} (hf : legal f) (d : Dir A) :
    cone R t d f = score R t (f 1) + ∑ i ∈ univ.erase d, ray R t i f := by
  apply add_right_cancel (b := ray R t d f)
  rw [fuse _ _ hf,total_split _ _ hf,add_assoc,sum_erase_add _ _ (mem_univ _)]

end Patch

end Virtual

end FiberBound
