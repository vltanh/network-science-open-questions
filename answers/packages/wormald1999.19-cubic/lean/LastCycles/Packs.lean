module

public import LastCycles.Roots

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}

abbrev Slot (r l : ℕ) := Fin r × Fin l

def nxt (u : Slot r l) : Slot r l := (u.1,finRotate l u.2)
def prv (u : Slot r l) : Slot r l := (u.1,(finRotate l).symm u.2)

@[simp] lemma nxt_prv (u : Slot r l) : nxt (prv u) = u := by
  simp only [nxt,prv,Equiv.apply_symm_apply,Prod.mk.eta]
@[simp] lemma prv_nxt (u : Slot r l) : prv (nxt u) = u := by
  simp only [nxt,prv,Equiv.symm_apply_apply,Prod.mk.eta]

lemma nxt_ne (hl : 3 ≤ l) (u : Slot r l) : nxt u ≠ u := by
  intro he
  have : NeZero l := ⟨by omega⟩
  have h : finRotate l u.2 = u.2 := congrArg Prod.snd he
  rw [finRotate_apply] at h
  have hh := congrArg Fin.val (add_left_cancel (h.trans (add_zero u.2).symm))
  rw [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at hh
  omega

lemma nxt_twice_ne (hl : 3 ≤ l) (u : Slot r l) : nxt (nxt u) ≠ u := by
  intro he
  have : NeZero l := ⟨by omega⟩
  have h : finRotate l (finRotate l u.2) = u.2 := congrArg Prod.snd he
  rw [finRotate_apply,finRotate_apply,add_assoc] at h
  have hh := congrArg Fin.val (add_left_cancel (h.trans (add_zero u.2).symm))
  rw [Fin.val_add,Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (show 1 < l by omega),
    Nat.mod_eq_of_lt (show 1+1 < l by omega)] at hh
  omega

lemma prv_ne_nxt (hl : 3 ≤ l) (u : Slot r l) : prv u ≠ nxt u :=
  fun he => nxt_twice_ne hl u (by rw [← he,nxt_prv])

abbrev Layout (V : Type) (r l : ℕ) := Slot r l ↪ V

def fits (f : Layout V r l) (G : Graph V) : Prop :=
  ∀ w, G (f w) (f (nxt w))

def packs (r l : ℕ) (G : Graph V) := univ.filter (fun f : Layout V r l => fits f G)

lemma fits_iff {f : Layout V r l} : f ∈ packs r l G ↔ fits f G := by simp [packs]

def single (f : Fin l ↪ V) : Layout V 1 l :=
  ⟨fun w => f w.2,fun _ _ he => Prod.ext (Subsingleton.elim _ _) (f.injective he)⟩

omit [Fintype V] in
lemma single_inj : Function.Injective (single (V:=V) (l:=l)) := by
  intro a b h
  exact Function.Embedding.ext fun i => congrArg (fun g : Layout V 1 l => g (0,i)) h

lemma single_fits {f : Fin l ↪ V} : fits (single f) G ↔ f ∈ roots l G := by
  refine ⟨fun h => mem_filter.mpr ⟨mem_univ _,fun i => h (0,i)⟩,?_⟩
  exact fun h i => root_edge h i.2

def avoids (f : Layout V r l) (g : Fin l ↪ V) : Prop := ∀ i j, g i ≠ f j

def extend (f : Layout V r l) (g : Fin l ↪ V) (h : avoids f g) :
    Layout V (r+1) l where
  toFun w := Fin.cases (motive := fun _ => V) (g w.2) (fun j => f (j,w.2)) w.1
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [Fin.cases_zero,Fin.cases_succ]
    · exact fun he => Prod.ext rfl (g.injective he)
    · exact fun he => (h x _ he).elim
    · exact fun he => (h y _ he.symm).elim
    intro he
    have := f.injective he
    simp at this
    simp [this]

lemma extend_fits (f : Layout V r l) (g : Fin l ↪ V) (h : avoids f g)
    (hf : f ∈ packs r l G) (hg : g ∈ roots l G) :
    extend f g h ∈ packs (r+1) l G := by
  apply fits_iff.mpr
  rintro ⟨i,j⟩
  induction i using Fin.cases with
  | zero => exact root_edge hg j
  | succ i => exact fits_iff.mp hf (i,j)

end LastCycles
