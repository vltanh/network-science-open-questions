module

public import EdgeOrders.Circle

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Circle

variable {V : Type} [Zero V] {R : V → V → Prop} {d : ℕ}

abbrev Fan (R : V → V → Prop) := {u : V // R 0 u}
abbrev Rest (V : Type) [Zero V] := {u : V // u ≠ 0}
abbrev Expanded (R : V → V → Prop) := Fan R ⊕ Rest V

/-- Each new clique vertex carries one of the old incident edges. -/
def expand (R : V → V → Prop) : Expanded R → Expanded R → Prop
  | .inl i,.inl j => i ≠ j
  | .inl i,.inr v => i.val = v.val
  | .inr v,.inl i => i.val = v.val
  | .inr v,.inr w => R v.val w.val

def project (R : V → V → Prop) : Expanded R → V
  | .inl _ => 0
  | .inr v => v.val

def mateOf (hl : ¬R 0 0) (i : Fan R) : Rest V :=
  ⟨i.val,fun he => hl (Eq.mp (congrArg (R 0) he) i.property)⟩

theorem expand_loopless (hl : ∀ u, ¬R u u) (x : Expanded R) : ¬expand R x x := by
  cases x with
  | inl => exact fun h => h rfl
  | inr v => exact hl v.val

theorem expand_symmetric (hs : ∀ u v, R u v → R v u) (x y : Expanded R)
    (h : expand R x y) : expand R y x := by
  cases x <;> cases y
  · exact Ne.symm h
  · exact h
  · exact h
  exact hs _ _ h

variable [Fintype V]

theorem fan_size (hr : ∀ u, (neighbours R u).card = d) :
    Fintype.card (Fan R) = d := by
  rw [Fintype.card_subtype]
  exact hr 0

theorem expanded_size (hr : ∀ u, (neighbours R u).card = d) :
    Fintype.card (Expanded R) = d + (Fintype.card V - 1) := by
  rw [Fintype.card_sum,fan_size hr, Fintype.card_subtype,filter_ne',card_erase_of_mem
    (mem_univ _),card_univ]

private theorem left_degree (hl : ¬R 0 0) (hr : ∀ u, (neighbours R u).card = d)
    (i : Fan R) : (neighbours (expand R) (.inl i)).card = d := by
  have h : (univ.filter (fun j : Fan R => i ≠ j)).card + 1 = d := by
    rw [filter_ne,card_erase_of_mem (mem_univ _),card_univ,fan_size hr]
    have hh : 0 < d := (fan_size hr) ▸ Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  have hh : (univ.filter (fun v : Rest V => i.val = v.val)).card = 1 := by
    refine card_eq_one.mpr ⟨mateOf hl i,?_⟩
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_singleton,Subtype.ext_iff,mateOf]
    exact eq_comm
  rw [neighbours,card_filter,Fintype.sum_sum_type]
  rw [← hh] at h
  rw [card_filter,card_filter] at h
  refine Eq.trans ?_ h
  refine congrArg₂ (· + ·) (sum_congr rfl fun a _ => ?_) (sum_congr rfl fun v _ => ?_)
  · by_cases he : i = a <;> simp [expand,he]
  by_cases he : i.val = v.val <;> simp [expand,he]

private theorem right_degree (hs : ∀ u v, R u v → R v u)
    (hr : ∀ u, (neighbours R u).card = d) (u : Rest V) :
    (neighbours (expand R) (.inr u)).card = d := by
  refine Eq.trans ?_ (hr u.val)
  refine card_bij (fun x _ => project R x) (fun x hx => ?_)
    (fun x hx y hy h => ?_) (fun v hv => ?_)
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    cases x with
    | inl i =>
      have h : i.val = u.val := (mem_filter.mp hx).2
      exact hs _ _ (h ▸ i.property)
    | inr => exact (mem_filter.mp hx).2
  · cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hi : i.val = u.val := (mem_filter.mp hx).2
        have hj : j.val = u.val := (mem_filter.mp hy).2
        exact congrArg Sum.inl (Subtype.ext (hi.trans hj.symm))
      | inr w => exact (w.property h.symm).elim
    | inr v =>
      cases y with
      | inl => exact (v.property h).elim
      | inr w => exact congrArg Sum.inr (Subtype.ext h)
  · by_cases h : v = 0
    · subst v
      exact ⟨.inl ⟨u.val,hs _ _ (mem_filter.mp hv).2⟩,
        mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    exact ⟨.inr ⟨v,h⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,rfl⟩

theorem expanded_regular (hl : ¬R 0 0) (hs : ∀ u v, R u v → R v u)
    (hr : ∀ u, (neighbours R u).card = d) (x : Expanded R) :
    (neighbours (expand R) x).card = d := by
  cases x with
  | inl i => exact left_degree hl hr i
  | inr u => exact right_degree hs hr u

private theorem intact (hl : ¬R 0 0) (hr : ∀ u, (neighbours R u).card = d)
    (S : Finset (Expanded R)) (hc : S.card < d) :
    ∃ i : Fan R, Sum.inl i ∉ S ∧ Sum.inr (mateOf hl i) ∉ S := by
  by_contra! he
  let g (i : Fan R) : Expanded R := if Sum.inl i ∈ S then .inl i else .inr (mateOf hl i)
  have hg (i : Fan R) : g i ∈ S := by
    unfold g
    split
    · assumption
    exact he _ (by assumption)
  have hinj : Function.Injective g := by
    intro i j h
    unfold g at h
    split at h <;> split at h
    · exact Sum.inl_injective h
    · contradiction
    · contradiction
    have eq : mateOf hl i = mateOf hl j := Sum.inr_injective h
    exact Subtype.ext (congrArg (fun v : Rest V => v.val) eq)
  have h := card_le_card_of_injOn (s := univ) g (fun _ _ => hg _) hinj.injOn
  rw [card_univ,fan_size hr] at h
  exact hc.not_ge h

omit [Fintype V] in
private theorem project_free {S : Finset (Expanded R)} (u : Rest V)
    (hu : Sum.inr u ∉ S) : u.val ∉ S.image (project R) := by
  intro h
  obtain ⟨x,hx,he⟩ := mem_image.mp h
  cases x with
  | inl i => exact u.property he.symm
  | inr v =>
    have he' : v = u := Subtype.ext he
    exact hu (he' ▸ hx)

/-- Projecting deletions to the old graph costs at most one vertex for
the entire clique. A surviving attachment links the two parts. -/
theorem expanded_solid (hl : ¬R 0 0) (hs : ∀ u v, R u v → R v u)
    (hr : ∀ u, (neighbours R u).card = d) (hc : solid R d) :
    solid (expand R) d := by
  intro S hS f hf
  obtain ⟨a,ha,hb⟩ := intact hl hr S hS
  let T := S.image (project R)
  let g (u : V) := if h : u ≠ 0 then f (.inr ⟨u,h⟩) else f (.inl a)
  have h₀ (i : Fan R) (hi : Sum.inl i ∉ S) : f (.inl i) = f (.inl a) := by
    by_cases he : i = a
    · rw [he]
    exact hf _ hi _ ha he
  have h₁ (v : Rest V) : g v.val = f (.inr v) := by simp [g,v.property]
  have h₂ (v : Rest V) (hv : v.val ∉ T) : Sum.inr v ∉ S :=
    fun h => hv (mem_image.mpr ⟨.inr v,h,rfl⟩)
  have h₃ (ht : 0 ∉ T) (v : V) (hv : v ∉ T) (he : R 0 v) : g 0 = g v := by
    let i : Fan R := ⟨v,he⟩
    have hi : Sum.inl i ∉ S := fun h => ht (mem_image.mpr ⟨.inl i,h,rfl⟩)
    have hg : g 0 = f (.inl a) := by simp [g]
    exact hg.trans ((h₀ _ hi).symm.trans ((hf _ hi _ (h₂ (mateOf hl i) hv) rfl).trans
      (h₁ (mateOf hl i)).symm))
  have hg (u : V) (hu : u ∉ T) (v : V) (hv : v ∉ T) (h : R u v) : g u = g v := by
    by_cases h₄ : u = 0
    · subst u
      exact h₃ hu v hv h
    by_cases h₅ : v = 0
    · subst v
      exact (h₃ hv u hu (hs _ _ h)).symm
    exact (h₁ ⟨u,h₄⟩).trans ((hf _ (h₂ ⟨u,h₄⟩ hu) _ (h₂ ⟨v,h₅⟩ hv) h).trans
      (h₁ ⟨v,h₅⟩).symm)
  have hall (x : Expanded R) (hx : x ∉ S) : f x = f (.inl a) := by
    cases x with
    | inl i => exact h₀ i hx
    | inr v =>
      have hh := hc T (card_image_le.trans_lt hS) g hg _
        (project_free v hx) _ (project_free (mateOf hl a) hb)
      rw [h₁,h₁] at hh
      exact hh.trans (hf _ hb _ ha rfl)
  exact fun x hx y hy => (hall x hx).trans (hall y hy).symm

end Circle

end EdgeOrders
