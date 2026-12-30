module

public import MayerRatios.Relabel

@[expose] public section

namespace MayerRatios.Graft

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

abbrev Branch (U : Finset ι) := {i // i ∈ U}

abbrev Trunk (U : Finset ι) := {i // i ∉ U}

variable (U : Finset ι) (a : Tree (Branch U)) (b : Tree (Trunk U)) (r : Option (Trunk U))

/-- Identify the detached root with r in the remaining tree. -/
def attach : Option (Branch U) → Option ι
  | none => r.map Subtype.val
  | some i => some i.val

def up (i : ι) : Option ι :=
  if h : i ∈ U then attach U r (a.parent ⟨i,h⟩) else (b.parent ⟨i,h⟩).map Subtype.val

def height (i : ι) : ℕ :=
  if h : i ∈ U then b.level r + a.depth ⟨i,h⟩ else b.depth ⟨i,h⟩

@[simp] lemma up_branch (i : Branch U) :
    up U a b r i.val = attach U r (a.parent i) := by simp [up,i.property]

@[simp] lemma up_trunk (i : Trunk U) :
    up U a b r i.val = (b.parent i).map Subtype.val := by simp [up,i.property]

@[simp] lemma height_branch (i : Branch U) :
    height U a b r i.val = b.level r + a.depth i := by simp [height,i.property]

@[simp] lemma height_trunk (i : Trunk U) :
    height U a b r i.val = b.depth i := by simp [height,i.property]

lemma height_option (v : Option (Trunk U)) :
    (v.map Subtype.val).elim 0 (height U a b r) = b.level v := by
  cases v <;> simp

lemma height_attach (v : Option (Branch U)) :
    (attach U r v).elim 0 (height U a b r) = b.level r + a.level v := by
  cases v with
  | none => rw [attach,level_none,add_zero,height_option]
  | some i => exact height_branch _ _ _ _ _

/-- Graft a onto b with the root of a attached at r. -/
def glue : Tree ι where
  parent := up U a b r
  depth := height U a b r
  step i := by
    by_cases h : i ∈ U
    · let j : Branch U := ⟨i,h⟩
      rw [show i = j.val from rfl,up_branch,height_branch,height_attach,a.level_step,add_assoc]
    · let j : Trunk U := ⟨i,h⟩
      rw [show i = j.val from rfl,up_trunk,height_trunk,height_option,b.level_step]

@[simp] lemma parent_branch (i : Branch U) :
    (glue U a b r).parent i.val = attach U r (a.parent i) := up_branch _ _ _ _ _

@[simp] lemma parent_trunk (i : Trunk U) :
    (glue U a b r).parent i.val = (b.parent i).map Subtype.val := up_trunk _ _ _ _ _

@[simp] lemma depth_branch (i : Branch U) :
    (glue U a b r).depth i.val = b.level r + a.depth i := height_branch _ _ _ _ _

@[simp] lemma depth_trunk (i : Trunk U) :
    (glue U a b r).depth i.val = b.depth i := height_trunk _ _ _ _ _

lemma attach_eq {U : Finset ι} {r s : Option (Trunk U)} {v w : Option (Branch U)}
    (h : attach U r v = attach U s w) : v = w := by
  cases v with
  | none =>
    cases w with
    | none => rfl
    | some j =>
      cases r with
      | none => simp [attach] at h
      | some i =>
        have h' : i.val = j.val := Option.some.inj h
        exact (i.property (h'.symm ▸ j.property)).elim
  | some i =>
    cases w with
    | none =>
      cases s with
      | none => simp [attach] at h
      | some j =>
        have h' : i.val = j.val := Option.some.inj h
        exact (j.property (h' ▸ i.property)).elim
    | some j => exact congrArg _ (Subtype.ext (Option.some.inj h))

lemma pieces_eq {U : Finset ι} {a a' : Tree (Branch U)} {b b' : Tree (Trunk U)}
    {r r' : Option (Trunk U)} (h : glue U a b r = glue U a' b' r') : a = a' ∧ b = b' := by
  constructor
  · apply parent_injective
    funext i
    apply attach_eq (r := r) (s := r')
    rw [←parent_branch U a b,←parent_branch U a' b',h]
  · apply parent_injective
    funext i
    apply Option.map_injective (f := Subtype.val) Subtype.val_injective
    rw [←parent_trunk U a b,←parent_trunk U a' b',h]

lemma point_shift {α : Type} (A : Tree α) (t : Tree ι) (z : ι → Draw d)
    (g : α → ι) (G : Option α → Option ι) (hs : ∀ i, G (some i) = some (g i))
    (hp : ∀ i, t.parent (g i) = G (A.parent i)) (v : Option α) :
    t.point z (G v) = t.point z (G none) + A.point (z ∘ g) v := by
  generalize h : A.level v = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    cases v with
    | none => simp
    | some i =>
      have hn : A.level (A.parent i) < n := by rw [←h,level_some,level_step]; omega
      rw [hs,point_step,point_step,hp,ih _ hn _ rfl,add_assoc]
      rfl

lemma point_branch (z : ι → Draw d) (i : Branch U) :
    (glue U a b r).point z (some i.val) =
      (glue U a b r).point z (r.map Subtype.val) + a.point (z ∘ Subtype.val) (some i) :=
  point_shift a _ z _ (attach U r) (fun _ => rfl) (parent_branch U a b r) (some i)

lemma point_trunk (z : ι → Draw d) (i : Trunk U) :
    (glue U a b r).point z (some i.val) = b.point (z ∘ Subtype.val) (some i) := by
  simpa using point_shift b _ z _ (Option.map Subtype.val) (fun _ => rfl)
    (parent_trunk U a b r) (some i)

end
end MayerRatios.Graft
