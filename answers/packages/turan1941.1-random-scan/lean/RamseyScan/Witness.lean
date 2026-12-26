module

public import RamseyScan.Trace

public section

namespace RamseyScan

open Finset Relation

variable {α : Type} {H : Family α} {x : α → Bool} {τ : α → ℕ} {T P h : ℕ}
    {c : Bool} {F : Option α → Finset α}

theorem Cut.live (K : Cut (Link H x τ T P c F) none h)
    {q : Option α} (hq : q ∈ K.kept) : Live H x τ T P c q := by
  rcases (K.fromStart _ hq).cases_tail with rfl|⟨p,-,hl⟩
  · exact trivial
  · exact hl.1

theorem Cut.time_le (K : Cut (Link H x τ T P c F) none h)
    {q : Option α} (hq : q ∈ K.kept) :
    cutoff τ P q ≤ cutoff τ P K.root := by
  have aux {u v} (h : ReflTransGen (Link H x τ T P c F) u v) :
      cutoff τ P v ≤ cutoff τ P u := by
    induction h with
    | refl => exact le_rfl
    | tail _ hb ih => exact hb.2.1.le.trans ih
  exact aux (K.fromRoot _ hq)

theorem Cut.top (K : Cut (Link H x τ T P c F) none h)
    (hn : none ∈ K.kept) : K.root = none := by
  have htop : P ≤ cutoff τ P K.root := K.time_le hn
  have hr := K.live K.inSet
  cases he : K.root with
  | none => rfl
  | some u =>
    rw [he] at hr htop
    exact (hr.2.1.not_ge htop).elim

theorem witness [Fintype α] (H : Family α) (x : α → Bool)
    (τ : α → ℕ) (T P h : ℕ) (c : Bool)
    (hτ : Function.Injective τ) (ht : T ≤ P) (hh : 2 ≤ h)
    (hp : Permanent H τ P)
    (bad : ∃ F ∈ H c, Mono (scan H x τ P) c F) :
    ∃ w : Fragment α, Tests H x τ T P h c (scan H x τ T) w := by
  classical
  obtain ⟨F,fit⟩ := find_cells H x τ T P c bad
  obtain ⟨K⟩ := truncate (Link H x τ T P c F) none h hh (cutoff τ P)
    (fun _ _ hl => hl.2.1)
  let f := Equiv.swap none K.root
  have inv (q : Option α) : f (f q) = q := Equiv.swap_apply_self _ _ _
  have froot : f K.root = none := Equiv.swap_apply_right _ _
  have fnone : f none = K.root := Equiv.swap_apply_left _ _
  let S := K.kept.image f
  let B := S.filter fun q => Blue (scan H x τ P) c (f q)
  let W : Fragment α := ⟨K.full,S,B,fun q => if q ∈ S then F (f q) else ∅⟩
  have mem {q} : q ∈ S ↔ f q ∈ K.kept := by
    constructor
    · intro hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      rwa [inv]
    · exact fun hq => mem_image.mpr ⟨f q,hq,inv q⟩
  have active {q} (hq : q ∈ S) := K.live (mem.mp hq)
  have top : none ∈ S := mem.mpr (fnone.symm ▸ K.inSet)
  have fsame {v : α} (hv : some v ∈ S) : f (some v) = some v := by
    apply Equiv.swap_apply_of_ne_of_ne (by simp)
    intro he
    have hn := mem.mp hv
    rw [he,froot] at hn
    exact Option.some_ne_none _ (he.trans (K.top hn))
  have ty {q} (hq : q ∈ S) :
      q ∈ W.blockers ↔ Blue (scan H x τ P) c (f q) :=
    (mem_filter.trans (and_iff_right hq))
  have cell {q} (hq : q ∈ S) : W.cells q = F (f q) := ite_eq_left hq
  have actual {q} (hne : q ≠ none) : f q ≠ K.root :=
    fun he => hne (f.injective (he.trans fnone.symm))
  have fullTop (hf : K.full = true) : K.root = none := by
    have shape := K.shape
    rw [ite_eq_left hf] at shape
    exact shape.1
  have lim {q} (hq : q ∈ S) (ha : q ≠ none ∨ W.isFinal = true) :
      cutoff τ P (f q) = cutoff τ P q := by
    cases q with
    | none => rw [fnone, fullTop (ha.resolve_left (by simp))]
    | some v => rw [fsame hq]
  have child {q : Option α} (hq : q ∈ S) (ha : q ≠ none ∨ W.isFinal = true)
      {v : α} (hl : Link H x τ T P c F (f q) (some v)) : some v ∈ S := by
    have hm := mem.mp hq
    have hs := K.closed _ hm (ha.imp_left actual) _ hl
    have hne : some v ≠ K.root := by
      intro he
      have lt := hl.2.1.trans_le (K.time_le hm)
      rw [he] at lt
      exact lt.false
    apply mem.mpr
    have h1 : f (some v) = some v :=
      Equiv.swap_apply_of_ne_of_ne (by simp) hne
    rwa [h1]
  refine ⟨W,top,filter_subset _ _,?_,?_,?_,?_,?_,?_⟩
  · have shape := K.shape
    have hs : #W.nodes = #K.kept := card_image_of_injective _ f.injective
    change if K.full then _ else _
    rw [hs]
    split
    next hb =>
      rw [ite_eq_left hb] at shape
      refine ⟨?_,shape.2⟩
      rw [ty top,fnone,shape.1]
      exact id
    next hb =>
      rwa [ite_eq_right hb] at shape
  · exact fun q hq => ite_eq_right hq
  · intro p hp' q hq he
    change p ∈ S at hp'
    change q ∈ S at hq
    rw [cell hp',cell hq] at he
    exact f.injective ((active hp').unique (active hq) fit hτ ht hp he)
  · intro q hq hb
    have hq' := active hq
    have hblue := (ty hq).mp hb
    rw [cell hq]
    refine ⟨((fit _ hq').2.1 hblue).1,
      fun v hv hp => hq'.permanent_blue fit hblue hv hp,?_,?_⟩
    · obtain ⟨v,hv,hl⟩ := hq'.blue_child fit hblue
      have label := (fit _ hq').1
      have lt := hl.2.1
      cases he : f q with
      | none => rw [he] at hblue; exact False.elim hblue
      | some u =>
        rw [he] at label hv hq' lt
        exact ⟨u,label _ rfl,v,hv,fun e => lt.ne (congrArg τ e.symm),
          hq'.1,hl.1.1,hq'.2.2.1,hl.1.2.2.1⟩
    · intro hn v hv hout
      have hne : f q ≠ some v := by
        intro he
        have heq : q = some v := by
          cases q with
          | none => exact (hn rfl).elim
          | some u => rwa [fsame hq] at he
        exact hout (heq ▸ hq)
      exact Bool.eq_not_of_ne fun hc =>
        hout (child hq (.inl hn) (hq'.blue_link fit hblue hv hne hc))
  · intro q hq hr
    have hq' := active hq
    have hred := mt (ty hq).mpr hr
    rw [cell hq]
    obtain ⟨hf,hx,he⟩ := hq'.red_early fit hτ ht hred
    refine ⟨hf,hx,he,?_⟩
    intro ha v hv hout he
    rw [← lim hq ha] at he
    by_contra hn
    exact hout (child hq ha (hq'.red_link fit hτ ht hred hv he hn))
  · intro v hv
    have hf := fsame hv
    have hq := active hv
    rw [hf] at hq
    have hty := ty hv
    rw [hf] at hty
    rw [cell hv,hf]
    refine ⟨(fit _ hq).1 _ rfl,hq.1,hq.2.1,hq.2.2.1,?_,?_,?_⟩
    · have memv := mem.mp hv
      rw [hf] at memv
      have hn := actual (show some v ≠ none by simp)
      rw [hf] at hn
      obtain ⟨p,hp',hl⟩ := K.parent _ memv hn
      have hm : f p ∈ S := mem_image_of_mem _ hp'
      have hle : cutoff τ P p ≤ cutoff τ P (f p) := by
        by_cases he : p = K.root
        · rw [he,froot]
          exact ((K.live K.inSet).bounds ht).2
        · have hpne : p ≠ none := by
            intro h
            exact he (h.trans (K.top (h ▸ hp')).symm)
          rw [show f p = p from Equiv.swap_apply_of_ne_of_ne hpne he]
      refine ⟨f p,hm,?_,hl.2.1.trans_le hle,?_⟩
      · rw [cell hm,inv]
        obtain ⟨w,hw,he⟩ := hl.2.2.2
        exact (Option.some.inj he).symm ▸ hw
      · rw [hty,ty hm,inv]
        exact hl.2.2.1
    · intro hb
      have hblue := hty.mp hb
      obtain ⟨u,hu,hl⟩ := hq.blue_child fit hblue
      have hm := child hv (.inl (by simp)) (by rwa [hf])
      refine ⟨u,hu,hm,?_,hl.2.1⟩
      rw [ty hm,fsame hm]
      exact fun h => hl.2.2.1.mp h hblue
    · intro u hu hm he
      have hu' := active hm
      rw [fsame hm] at hu'
      rw [ty hm,fsame hm,hty] at he
      exact hq.same_type hu' fit hτ ht hu he

end RamseyScan
