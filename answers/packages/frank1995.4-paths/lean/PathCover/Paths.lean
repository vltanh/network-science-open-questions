module

public import PathCover.Lift
public import PathCover.Forest

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathCover

variable {V : Type}

/-- Fresh edges forming disjoint paths raise vertex connectivity by one. See `thm:paths`. -/
theorem paths (V : Type) [Fintype V] (G : Arc V) (k : ℕ)
    (hs : (∀ ⦃x y⦄, G x y → G y x)) (hn : k + 2 ≤ Fintype.card V)
    (hg : ∀ p, Gap G p → spanOf p + k ≤ Fintype.card V) :
    ∃ H : Arc V, (∀ ⦃x y⦄, H x y → H y x) ∧ Fresh G H ∧ Linear H ∧ Raises G H k ∧
      Short H (Fintype.card V - k) := by
  let m := Fintype.card V - k
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hb : Bound G m := by
    intro p hp
    have h := hg p hp
    dsimp [m]
    omega
  obtain ⟨f,hf⟩ := permutation V G m hm hb
  let H : Arc V := fun x y => x ≠ y ∧ ¬G x y ∧ (f x = y ∨ f y = x)
  have sym : ∀ ⦃x y⦄, H x y → H y x := by
    intro x y h
    exact ⟨h.1.symm,fun a => h.2.1 (hs a),h.2.2.symm⟩
  have fresh : Fresh G H := fun _ _ h => ⟨h.1,h.2.1⟩
  have sp : Spans G H m := by
    intro p hp
    obtain ⟨x,hx,hy⟩ := hf p hp
    obtain ⟨ne,no⟩ := hp.1.2.2 x hx (f x) hy
    exact ⟨x,hx,f x,hy,ne,no,Or.inl rfl⟩
  have deg : ∀ x y z w, H x y → H x z → H x w → y = z ∨ y = w ∨ z = w := by
    intro x y z w hy hz hw
    rcases hy.2.2 with a|a <;> rcases hz.2.2 with b|b
    · exact Or.inl (a.symm.trans b)
    · rcases hw.2.2 with c|c
      · exact Or.inr (Or.inl (a.symm.trans c))
      · exact Or.inr (Or.inr (f.injective (b.trans c.symm)))
    · rcases hw.2.2 with c|c
      · exact Or.inr (Or.inr (b.symm.trans c))
      · exact Or.inr (Or.inl (f.injective (a.trans c.symm)))
    · exact Or.inl (f.injective (a.trans b.symm))
  obtain ⟨F,sub,mir,cov,lin,short⟩ := prune V G H m hs hb sym fresh sp deg
  refine ⟨F,mir,fun x y h => fresh x y (sub x y h),lin,?_,short⟩
  intro p h
  have gap : Gap G p := by
    refine ⟨h.1,h.2.1,?_⟩
    intro x hx y hy
    obtain ⟨ne,no⟩ := h.2.2 x hx y hy
    exact ⟨ne,fun e => no (Or.inl e)⟩
  have ne : spanOf p ≠ m := by
    intro he
    obtain ⟨x,hx,y,hy,edge⟩ := cov p ⟨gap,he⟩
    exact (h.2.2 x hx y hy).2 (Or.inr edge)
  have b := hb p gap
  dsimp [m] at ne b
  omega

end PathCover
