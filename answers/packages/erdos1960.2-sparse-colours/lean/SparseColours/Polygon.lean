module

public import SparseColours.CopyPairs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} {n m k l : ℕ} {S T U : Pattern V} {z : Word V}
variable [NeZero l] {f g : ZMod l ↪ V}

def side (f : ZMod l ↪ V) (i : ZMod l) : Finset V := {f i,f (i+1)}

def polygon (f : ZMod l ↪ V) : Pattern V := univ.image (side f)

omit [NeZero l] in
lemma shift_ne (hl : 3 ≤ l) (i : ZMod l) : i ≠ i+1 := by
  intro h
  have h₁ : (1:ZMod l) = 0 := (add_left_cancel (h.symm.trans (add_zero i).symm))
  have hh := (ZMod.natCast_eq_zero_iff 1 l).mp (by simpa using h₁)
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hh

omit [NeZero l] in
lemma shift_twice (hl : 3 ≤ l) (i : ZMod l) : i ≠ i+1+1 := by
  intro h
  have h₁ : (1:ZMod l)+1 = 0 := add_left_cancel
    ((add_assoc i 1 1).symm.trans (h.symm.trans (add_zero i).symm))
  have hh := (ZMod.natCast_eq_zero_iff 2 l).mp (by norm_num; rwa [← one_add_one_eq_two])
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hh

omit [NeZero l] in
lemma side_inj (hl : 3 ≤ l) (f : ZMod l ↪ V) : Function.Injective (side f) := by
  intro i j he
  have hh : f i ∈ side f j := he ▸ (by simp [side] : f i ∈ side f i)
  have hh' : f j ∈ side f i := he.symm ▸ (by simp [side] : f j ∈ side f j)
  simp only [side,mem_insert,mem_singleton,EmbeddingLike.apply_eq_iff_eq] at hh hh'
  rcases hh with h|h
  · exact h
  rcases hh' with h'|h'
  · exact h'.symm
  exact ((shift_twice hl i) (h.trans (congrArg (·+1) h'))).elim

lemma polygon_size (hl : 3 ≤ l) (f : ZMod l ↪ V) : (polygon f).card = l := by
  rw [polygon,card_image_of_injective _ (side_inj hl f),card_univ,ZMod.card]

lemma polygon_valid [Fintype V] (hl : 3 ≤ l) (f : ZMod l ↪ V) : validEdges (polygon f) := by
  intro a h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨⟨(f i,f (i+1)),mem_offDiag.mpr
    ⟨mem_univ _,mem_univ _,f.injective.ne (shift_ne hl _)⟩⟩,rfl⟩

lemma in_side (f : ZMod l ↪ V) (i : ZMod l) : side f i ∈ polygon f :=
  mem_image_of_mem _ (mem_univ _)

lemma advance {i : ZMod l} {v : V} (hv : v ≠ f (i+1)) (he : {f (i+1),v} ∈ polygon f) :
    v = f i ∨ v = f (i+1+1) := by
  obtain ⟨j,_,hh⟩ := mem_image.mp he
  have ha : f (i+1) ∈ side f j := by rw [hh]; simp
  have hb : v ∈ side f j := by rw [hh]; simp
  simp only [side,mem_insert,mem_singleton] at ha hb
  rcases ha with h|h
  · rw [← f.injective h] at hb
    exact Or.inr (hb.resolve_left hv)
  rw [← add_right_cancel (f.injective h)] at hb
  exact Or.inl (hb.resolve_right hv)

lemma shift_induction {P : ZMod l → Prop} (u : ZMod l) (h : P u) (hs : ∀ i, P i → P (i+1)) :
    ∀ i, P i := by
  have he (k : ℕ) : P (u+k) := by
    induction k with
    | zero => simpa
    | succ k ih => simpa only [Nat.cast_succ,← add_assoc] using hs (u+k) ih
  intro i
  simpa using he (i-u).val

lemma polygon_unique (hl : 3 ≤ l) (he : polygon f = polygon g)
    (h : f 0 = g 0) (h' : f 1 = g 1) : f = g := by
  have hh (i : ZMod l) : f i = g i ∧ f (i+1) = g (i+1) := by
    refine shift_induction (P:=fun t => f t = g t ∧ f (t+1) = g (t+1)) 0 ⟨h,by simpa⟩ ?_ i
    rintro j ⟨hj,hj'⟩
    have hw : {g (j+1),f (j+1+1)} ∈ polygon g := by
      rw [← he,← hj']; exact in_side f _
    have h₁ : f (j+1+1) ≠ g (j+1) := by
      rw [← hj']; exact f.injective.ne (shift_ne hl _).symm
    have h₂ : f (j+1+1) ≠ g j := by
      rw [← hj]; exact f.injective.ne (shift_twice hl _).symm
    exact ⟨hj',(advance h₁ hw).resolve_left h₂⟩
  exact Function.Embedding.ext fun i => (hh i).1

end SparseColours.Occ
