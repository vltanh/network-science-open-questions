module

public import SafeSwitches.Obstruction

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}

omit [DecidableEq V] in
theorem undo (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v)
    (hs : Simple G) (hux : G u x) (hvx : ¬G v x) :
    minus (plus (shift G u v x) x u) v x = G := by
  funext a b
  have hxu' := hs.1 _ _ hux
  have hxv' : ¬G x v := fun e => hvx (hs.1 _ _ e)
  apply propext
  simp only [shift,minus,plus,ends]
  grind

theorem makeFrame (hg : Good W (q+1) G) (hu : u ∈ W) (hv : v ∈ W)
    (hx : x ∈ only W G u v) (hd : degree W G u ≤ degree W G v) :
    Frame W q (shift G u v x) x u v := by
  obtain ⟨xu,xv,uv⟩ := clash hg.1 hx
  obtain ⟨xw,_,ux,vx⟩ := mem_only.mp hx
  have restored := undo uv xu xv hg.1 ux vx
  have h : Strong W (q+1) (minus (plus (shift G u v x) x u) v x) :=
    restored.symm ▸ hg.2
  have g : Support W q (shift G u v x) x u :=
    ⟨hg.1.shiftEdge xv.symm, xw, hu, xu, h.mono fun _ _ g => g.1⟩
  refine ⟨g,hv,Or.inr (.inl ⟨rfl,rfl⟩),?_,?_⟩
  · simp only [shift,plus,minus,ends]
    grind
  · have un : nbr W (shift G u v x) u = (nbr W G u).erase x := by
      ext a
      simp only [mem_nbr, mem_erase, shift, plus, minus, ends]
      grind
    have vn : nbr W (shift G u v x) v = insert x (nbr W G v) := by
      ext a
      simp only [mem_nbr, mem_insert, shift, plus, minus, ends]
      grind
    have um : x ∈ nbr W G u := mem_nbr.mpr ⟨xw,ux⟩
    have vm : x ∉ nbr W G v := fun e => vx (mem_nbr.mp e).2
    unfold degree at hd ⊢
    rw [un,vn,card_insert_of_notMem vm]
    have := card_erase_add_one um
    omega

/-- A single safe switch can redirect a prescribed edge towards a higher degree. See `thm:transfer`. -/
theorem transfer (W : Finset V) (q : ℕ) (G : Graph V) (u v x : V)
    (hg : Good W (q+1) G) (hu : u ∈ W) (hv : v ∈ W)
    (hx : x ∈ only W G u v) (hd : degree W G u ≤ degree W G v) :
    ∃ y, Legal W G u v x y ∧ Good W (q+1) (swapEdges G u v x y) := by
  obtain ⟨xu,xv,uv⟩ := clash hg.1 hx
  obtain ⟨_,_,ux,vx⟩ := mem_only.mp hx
  have h := makeFrame hg hu hv hx hd
  by_contra no
  have bad : Fails W q (shift G u v x) x u v := by
    intro y hy g
    apply no
    have ym : y ∈ only W G v u := by
      simp only [mem_options, mem_only, shift, plus, minus, ends] at hy ⊢
      grind
    have leg : Legal W G u v x y := ⟨hu,hv,uv,hx,ym⟩
    exact ⟨y, leg, leg.simple hg.1, g⟩
  by_cases full : Strong W (q+1) (shift G u v x)
  · exact h.free full bad
  obtain ⟨A, a⟩ := h.toSupport.least full
  have s : Split W q (shift G u v x) x u v A (A.erase v)
      ((bd W (shift G u v x) A).erase v) (far W (shift G u v x) A) :=
    ⟨h,a,rfl,rfl,rfl⟩
  exact s.fail bad ((undo uv xu xv hg.1 ux vx).symm ▸ hg.2)

end SafeSwitches
