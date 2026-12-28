module

public import BipartiteWalk.Trace

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type} [LinearOrder V] {c : V → Bool} {s : Finset V}
  {p : V → V} {x y z a b u v : V} {r : V} {q : V → V}

/-- The remaining nonroot vertices are closed under taking nonroot parents. -/
def Closed (r : V) (p : V → V) (s : Finset V) : Prop :=
  r ∉ s ∧ ∀ v ∈ s, p v = r ∨ p v ∈ s

omit [LinearOrder V] in
lemma ancestor (hs : Closed r p s) (hv : v ∈ s) (hg : Gate {r} p v u) : u ∈ s := by
  induction hg with
  | stop => exact hv
  | next h _ ih => exact ih ((hs.2 _ hv).resolve_left (by simpa using h))

lemma find_leaf (hp : Forest c {r} p) (hs : Closed r p s) (he : s.Nonempty) :
    leaf r p s ∈ s ∧ leaf r p s ∉ s.image p := by
  obtain ⟨x,hx⟩ := he
  have hg := gate_spec hp x
  have hr : r ∈ s.image p := mem_image.mpr ⟨_,ancestor hs hx hg,mem_singleton.mp hg.inside⟩
  have h : (s \ s.image p).Nonempty := by
    refine sdiff_nonempty.mpr ?_
    intro h
    exact hs.1 ((eq_of_subset_of_card_le h card_image_le).symm ▸ hr)
  unfold leaf
  rw [dite_eq_left h]
  exact mem_sdiff.mp (min'_mem _ h)

lemma smaller (hs : Closed r p s) (hv : v ∉ s.image p) : Closed r p (s.erase v) := by
  refine ⟨fun h ↦ hs.1 (mem_of_mem_erase h),?_⟩
  intro w hw
  have h := mem_of_mem_erase hw
  rcases hs.2 w h with he | hi
  · exact .inl he
  · exact .inr (mem_erase.mpr ⟨fun a ↦ hv (mem_image.mpr ⟨w,h,a⟩),hi⟩)

lemma peel_step (c : V → Bool) (r : V) (p : V → V)
    (hv : v ∈ s) (e : leaf r p s = v) :
    let w := peel c r p #(s.erase v) (s.erase v)
    peel c r p #s s = if c v = c r then (w.1,p v :: w.2) else (p v :: w.1,w.2) := by
  rw [← card_erase_add_one hv,peel,e]

lemma support (hp : Forest c {r} p) (hs : Closed r p s) :
    let w := peel c r p #s s
    ∀ v, (v ∈ w.1 ∨ v ∈ w.2) ↔ v ∈ s.image p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | he
    · subst s; simp [peel]
    let u := leaf r p s
    obtain ⟨hu,hn⟩ := find_leaf hp hs he
    have h := ih _ (erase_ssubset hu) (smaller hs hn)
    have im : s.image p = insert (p u) ((s.erase u).image p) := by
      rw [← image_insert,insert_erase hu]
    dsimp only
    rw [peel_step c r p hu rfl,im]
    intro v
    have hv := h v
    dsimp only [u] at *
    split <;> simp only [List.mem_cons,mem_insert] <;> tauto

lemma inject (hp : Forest c {r} p) (hq : Forest c {r} q)
    (hs : Closed r p s) (ht : Closed r q s)
    (hw : peel c r p #s s = peel c r q #s s) :
    ∀ v ∈ s, p v = q v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | he
    · subst s; simp
    have hi : s.image p = s.image q := by
      ext v
      rw [← support hp hs v,← support hq ht v,hw]
    have hl : leaf r q s = leaf r p s := by simp [leaf,hi]
    obtain ⟨hu,hn⟩ := find_leaf hp hs he
    rw [peel_step c r p hu rfl,peel_step c r q hu hl] at hw
    have h : p (leaf r p s) = q (leaf r p s) ∧
        peel c r p #(s.erase (leaf r p s)) (s.erase (leaf r p s)) =
        peel c r q #(s.erase (leaf r p s)) (s.erase (leaf r p s)) := by
      split at hw <;> simp only [Prod.mk.injEq,List.cons.injEq] at hw <;>
        exact ⟨by tauto,Prod.ext (by tauto) (by tauto)⟩
    intro v hv
    by_cases e : v = leaf r p s
    · exact e.symm ▸ h.1
    exact ih _ (erase_ssubset hu) (smaller hs hn) (smaller ht (by rwa [← hi]))
      h.2 v (mem_erase.mpr ⟨e,hv⟩)

lemma written (hp : Forest c {r} p) (hs : Closed r p s) :
    let w := peel c r p #s s
    w.1.length = #(inside c s (!c r)) ∧ w.2.length = #(inside c s (c r)) ∧
      (∀ v ∈ w.1, c v = c r) ∧ (∀ v ∈ w.2, c v = !c r) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | he
    · subst s; simp [peel,inside]
    let u := leaf r p s
    obtain ⟨hu,hn⟩ := find_leaf hp hs he
    obtain ⟨hl,hr,hv,hw⟩ := ih _ (erase_ssubset hu) (smaller hs hn)
    have hc : c (p u) = !c u := hp.2.1 _ (by
      rw [mem_singleton]
      exact fun h ↦ hs.1 (h ▸ hu))
    dsimp only
    rw [peel_step c r p hu rfl]
    split
    · rename_i h
      have ha := card_erase_add_one (show u ∈ inside c s (c r) from mem_filter.mpr ⟨hu,h⟩)
      have hb : u ∉ inside c s (!c r) := fun e ↦ by
        have := (mem_filter.mp e).2
        grind
      simp only [List.length_cons,List.mem_cons,hl,hr]
      unfold inside at *
      rw [filter_erase,filter_erase,erase_eq_of_notMem hb,ha]
      exact ⟨rfl,rfl,hv,fun v hv ↦ hv.elim (fun e ↦ by rw [e,hc,h]) (hw v)⟩
    · rename_i h
      have h' : c u = !c r := by cases e : c r <;> grind
      have ha := card_erase_add_one (show u ∈ inside c s (!c r) from mem_filter.mpr ⟨hu,h'⟩)
      have hb : u ∉ inside c s (c r) := fun e ↦ h (mem_filter.mp e).2
      simp only [List.length_cons,List.mem_cons,hl,hr]
      unfold inside at *
      rw [filter_erase,filter_erase,erase_eq_of_notMem hb,ha]
      exact ⟨rfl,rfl,fun v he ↦ he.elim (fun e ↦ by rw [e,hc,h',Bool.not_not]) (hv v),hw⟩

lemma root_last (hp : Forest c {r} p) (hs : Closed r p s) (he : s.Nonempty) :
    ∃ t, (peel c r p #s s).1 = t ++ [r] := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨hu,hn⟩ := find_leaf hp hs he
    rw [peel_step c r p hu rfl]
    rcases (s.erase (leaf r p s)).eq_empty_or_nonempty with h | h
    · have hv : p (leaf r p s) = r := (hs.2 _ hu).resolve_right fun he ↦ by
        have hh := mem_erase.mpr (show p (leaf r p s) ≠ leaf r p s ∧ p (leaf r p s) ∈ s
          from ⟨fun ha ↦ hn (mem_image.mpr ⟨_,hu,ha⟩),he⟩)
        simp [h] at hh
      have hh : c (leaf r p s) ≠ c r := by
        have hc := hp.2.1 (leaf r p s) (by
          rw [mem_singleton]
          exact fun h ↦ hs.1 (h ▸ hu))
        grind
      exact ⟨[],by simp [h,hv,hh,peel]⟩
    obtain ⟨l,hl⟩ := ih _ (erase_ssubset hu) (smaller hs hn) h
    split
    · exact ⟨l,hl⟩
    · exact ⟨p (leaf r p s) :: l,by simp [hl]⟩

end BipartiteWalk
