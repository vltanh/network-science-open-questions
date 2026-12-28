module

public import TupleAgreement.Final

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X A B : Type} {m : ℕ} [Fintype X]

private theorem canCompare (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {v : X → B} {S : Finset X} (hv : oneBlock v S)
    (hr : 2 ≤ #S) (hr' : #S < Fintype.card X) (s : X) :
    (window m (exception s) v .joint).Nonempty := by
  obtain ⟨x,y,hx,hy,hs⟩ : ∃ x y, x ∈ S ∧ y ∉ S ∧ (s = x ∨ s = y) := by
    by_cases h : s ∈ S
    · obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card (s:=S) (t:=univ) (by simpa using hr')
      exact ⟨s,y,h,hy,Or.inl rfl⟩
    obtain ⟨x,hx,_⟩ := exists_mem_ne hr s
    exact ⟨x,s,hx,h,Or.inr rfl⟩
  obtain ⟨a,ha,hax⟩ := exists_mem_ne hr x
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hay : a ≠ y := fun h => hy (h ▸ ha)
  obtain ⟨p,hp,hq,hrp⟩ := firstAnchor hm hn hxy hax hay
  have hvp : vote v p = 1 := by
    apply headVote hm hrp
    · rw [hp]; exact (hv a x).2 (Or.inr ⟨ha,hx⟩)
    · rw [hq,ne_eq,hv a y]; simp [hay,hy]
  refine ⟨p,(joint _ _ _).2 ?_⟩
  rw [signed,hvp,outcomeVote hm,hp,hq]
  rcases hs with rfl|rfl <;> simp [hxy.symm]

/-- A singleton exception tested against a single nonsingleton block, `lem:block`. -/
theorem blockLaw {X B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {v : X → B} {S : Finset X} (hv : oneBlock v S)
    (hr : 2 ≤ #S) (hr' : #S < Fintype.card X) (s : X) :
    (window m (exception s) v .joint).Nonempty ∧
      index m (exception s) v .joint = if s ∈ S then -1 else 1 := by
  let u := exception s
  let W := window m u v .joint
  have he : W.Nonempty := canCompare hm hn hv hr hr' s
  refine ⟨he, ?_⟩
  have hsign : ∀ p ∈ W, signed u v p = if s ∈ S then -1 else 1 := by
    intro p hp
    have hs := (joint u v p).1 hp
    rw [signed,blockVote hv] at hs ⊢
    unfold u at hs ⊢
    rw [outcomeVote hm] at hs ⊢
    have hd := different p
    split_ifs at hs ⊢ <;> grind
  exact jointRatio he hsign

/-- Under fixed margins the joint ratio can be biased in either direction, `thm:blockbias`. -/
theorem blockBias {X B : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) {v : X → B} {S : Finset X} (hv : oneBlock v S)
    (hr : 2 ≤ #S) (hr' : #S < Fintype.card X) :
    (∑ s : X, index m (exception s) v .joint) / Fintype.card X =
      1 - 2 * (#S:ℚ) / (Fintype.card X : ℚ) := by
  have hk (s : X) : index m (exception s) v .joint =
      1 - (if s ∈ S then 2 else 0) := by
    rw [(blockLaw hm hn hv hr hr' s).2]
    split <;> norm_num
  have hn' : (0:ℚ) < Fintype.card X := by exact_mod_cast (show 0 < Fintype.card X by omega)
  simp only [hk,sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [sub_div,div_self hn'.ne',mul_comm]

end TupleAgreement
