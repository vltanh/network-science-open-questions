module

public import SphereContributions.Forest

/-! A degree-three reduction preserving the multiplicity bound. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {I X : Type} [DecidableEq I] [DecidableEq X]
variable {b : I → Finset X} {E F R A B : Finset I}
variable {e f g : I} {v x y z : X}

omit [DecidableEq I] in
theorem other_end (h : goodKernel b E) (he : e ∈ E) (hv : v ∈ b e) :
    ∃ x, v ≠ x ∧ b e = {v,x} := by
  obtain ⟨x,y,hxy,hb⟩ := card_eq_two.mp (h.1 e he)
  rw [hb] at hv
  rcases mem_insert.mp hv with rfl | hm
  · exact ⟨_,hxy,hb⟩
  · rw [mem_singleton] at hm
    subst v
    exact ⟨_,hxy.symm,hb.trans (pair_comm _ _)⟩

private theorem exhaust {F : Finset X} (h : goodKernel b E) (hr : R ⊆ E)
    (he : e ∈ E) (hne : e ∉ R) (hex : x ∈ b e) (hx : x ∈ F)
    (hp : 2 ≤ #(R.filter fun i => b i = F)) :
    E.filter (fun i => x ∈ b i) = insert e (R.filter fun i => b i = F) := by
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi'
    · exact mem_filter.mpr ⟨he,hex⟩
    obtain ⟨hir,hb⟩ := mem_filter.mp hi'
    exact mem_filter.mpr ⟨hr hir, hb.symm ▸ hx⟩
  · rw [card_insert_of_notMem (fun h' => hne (mem_filter.mp h').1)]
    exact (h.2.1 x).trans (by omega)

private theorem choose_two (h : goodKernel b E) (hr : R ⊆ E)
    (he : e ∈ E) (hf : f ∈ E) (hg : g ∈ E)
    (hen : e ∉ R) (hfn : f ∉ R) (hgn : g ∉ R)
    (heg : e ≠ g) (hfg : f ≠ g)
    (he' : b e = {v,x}) (hf' : b f = {v,y}) (hg' : b g = {v,z})
    (hxy : x ≠ y) :
    #(R.filter fun i => b i = {x,y}) ≤ 1 ∨
      (x ≠ z ∧ #(R.filter fun i => b i = {x,z}) ≤ 1) := by
  by_cases bt : #(R.filter fun i => b i = {x,y}) ≤ 1
  · exact .inl bt
  have dx := exhaust (F := {x,y}) h hr he hen
    (by simp [he'] : x ∈ b e) (by simp) (by omega)
  have dy := exhaust (F := {x,y}) h hr hf hfn
    (by simp [hf'] : y ∈ b f) (by simp) (by omega)
  have hxz : x ≠ z := by
    intro h'
    have hh : g ∈ E.filter fun i => x ∈ b i := mem_filter.mpr ⟨hg, by simp [hg',h']⟩
    rw [dx] at hh
    exact hgn (mem_filter.mp ((mem_insert.mp hh).resolve_left heg.symm)).1
  have hyz : y ≠ z := by
    intro h'
    have hh : g ∈ E.filter fun i => y ∈ b i := mem_filter.mpr ⟨hg, by simp [hg',h']⟩
    rw [dy] at hh
    exact hgn (mem_filter.mp ((mem_insert.mp hh).resolve_left hfg.symm)).1
  right
  refine ⟨hxz, ?_⟩
  have hz : (R.filter fun i => b i = {x,z}) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro i hi hb
    have hh : i ∈ E.filter fun t => x ∈ b t := mem_filter.mpr ⟨hr hi,by simp [hb]⟩
    rw [dx] at hh
    have hh' := (mem_filter.mp ((mem_insert.mp hh).resolve_left
      (show i ≠ e from fun eq => hen (eq ▸ hi)))).2
    have : y ∈ b i := by simp [hh']
    simp [hb,hxy.symm,hyz] at this
  simp [hz]

/-- At degree three a choice of two incidences creates neither a loop nor a triple edge. -/
theorem splice_choice (h : goodKernel b E)
    (hu : E.filter (fun i => v ∈ b i) = {e,f,g}) (hef : e ≠ f)
    (heg : e ≠ g) (hfg : f ≠ g) :
    ∃ a d k x y, ({a,d,k} : Finset I) = {e,f,g} ∧
      a ≠ d ∧ a ≠ k ∧ d ≠ k ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
      b a = {v,x} ∧ b d = {v,y} ∧
      #((E \ {e,f,g}).filter fun i => b i = {x,y}) ≤ 1 := by
  have he := mem_filter.mp (show e ∈ E.filter (fun i => v ∈ b i) by rw [hu]; simp)
  have hf := mem_filter.mp (show f ∈ E.filter (fun i => v ∈ b i) by rw [hu]; simp)
  have hg := mem_filter.mp (show g ∈ E.filter (fun i => v ∈ b i) by rw [hu]; simp)
  obtain ⟨x,hx,ax⟩ := other_end h he.1 he.2
  obtain ⟨y,hy,ay⟩ := other_end h hf.1 hf.2
  obtain ⟨z,hz,az⟩ := other_end h hg.1 hg.2
  let R := E \ {e,f,g}
  have hr : R ⊆ E := sdiff_subset
  have hen : e ∉ R := by simp [R]
  have hfn : f ∉ R := by simp [R]
  have hgn : g ∉ R := by simp [R]
  have swap : ({e,g,f} : Finset I) = {e,f,g} := by ext; simp; tauto
  by_cases hxy : x = y
  · subst y
    have hxz : x ≠ z := by
      intro h'
      subst z
      have hs : ({e,f,g} : Finset I) ⊆ E.filter (fun i => b i = {v,x}) := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [he.1,hf.1,hg.1,ax,ay,az]
      have bound := (card_le_card hs).trans (h.2.2 _)
      simp [hef,heg,hfg] at bound
    have t := choose_two h hr he.1 hg.1 hf.1 hen hgn hfn hef hfg.symm ax az ay hxz
    exact ⟨e,g,f,x,z,swap,heg,hef,hfg.symm,hx,hz,hxz,ax,az,
      t.resolve_right (fun hh => hh.1 rfl)⟩
  · rcases choose_two h hr he.1 hf.1 hg.1 hen hfn hgn heg hfg ax ay az hxy with t | ⟨hxz,t⟩
    · exact ⟨e,f,g,x,y,rfl,hef,heg,hfg,hx,hy,hxy,ax,ay,t⟩
    · exact ⟨e,g,f,x,z,swap,heg,hef,hfg.symm,hx,hz,hxz,ax,az,t⟩

end

end SphereContributions
