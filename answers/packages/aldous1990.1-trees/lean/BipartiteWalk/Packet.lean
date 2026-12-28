module

public import BipartiteWalk.Reveal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type} [LinearOrder V] {c : V → Bool} {s : Finset V}
  {p : V → V} {x y z a b u v : V} [Fintype V]

lemma mem_draw :
    (u,v) ∈ draw c s x ↔ c u = c x ∧ c v = !c x ∧ (u ∉ s ∨ v ∉ s) := by
  simp only [draw,side,inside,mem_sdiff,mem_product,mem_filter,mem_univ,true_and]
  grind

lemma mem_decorated :
    (p,a,b) ∈ decorated c s x ↔ Forest c s p ∧ Mark c s p x a b := by
  simp [decorated]

def Offered (c : V → Bool) (s : Finset V) (p : V → V) (x : V) (q : Packet V) : Prop :=
  let (k,(a,b),w) := q
  Ready c s p a b ∧ owner s p (tip c s p a b) ∈ parents c s x k ∧ w ∈ spare c s x k

lemma offered_direct {w : V × V} :
    Offered c s p x (.direct,(a,b),w) ↔
    Ready c s p a b ∧ Mark c s p x a b ∧ w ∈ draw c s x := by
  simp only [Offered,parents,mem_singleton,spare]
  constructor
  · rintro ⟨hr,ho,hw⟩
    have h := readyColor hr
    rw [ho] at h
    exact ⟨hr,⟨h.symm,by rw [hr.1,h],hr.2.1,ho⟩,hw⟩
  · rintro ⟨hr,hm,hw⟩
    exact ⟨hr,hm.2.2.2,hw⟩

lemma offered_via (hp : Forest c s p) :
    Offered c s p x (.via,(a,b),u,v) ↔
      Ready c s p a b ∧ c a = c x ∧ u ∈ s ∧ c u = !c x ∧ v = x := by
  simp only [Offered,parents,spare,mem_product,inside,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hr,⟨_,he⟩,⟨hu,hc⟩,hv⟩
    exact ⟨hr,(readyColor hr).symm.trans he,hu,hc,hv⟩
  · rintro ⟨hr,h,hu,hc,hv⟩
    exact ⟨hr,⟨owner_mem hp _,(readyColor hr).trans h⟩,⟨hu,hc⟩,hv⟩

lemma offered_same (hp : Forest c s p) :
    Offered c s p x (.same,(a,b),u,v) ↔
      Ready c s p a b ∧ c a = !c x ∧ c u = !c x ∧ v = x := by
  simp only [Offered,parents,spare,side,mem_product,inside,mem_filter,mem_singleton,mem_univ,true_and]
  constructor
  · rintro ⟨hr,⟨_,he⟩,hc,hv⟩
    exact ⟨hr,(readyColor hr).symm.trans he,hc,hv⟩
  · rintro ⟨hr,h,hc,hv⟩
    exact ⟨hr,⟨owner_mem hp _,(readyColor hr).trans h⟩,hc,hv⟩

omit [Fintype V] [LinearOrder V] in
lemma waiting (hp : Forest c s p) (hx : x ∈ s) :
    Mark c s p x a b ∧ ¬ Ready c s p a b ↔
    a = x ∧ c b = !c x ∧ c (owner s p b) = !c x := by
  have ha : a ∈ s → owner s p a = a := fun h ↦ owner_old hp h
  have hx' := owner_old hp hx
  rw [mark_test]
  unfold Ready
  cases h : c x <;> grind

lemma prepare_ok (hp : Forest c s p) (hx : x ∈ s)
    (hm : Mark c s p x a b) (hd : (u,v) ∈ draw c s x) :
    Offered c s p x (prepare c s p x ((a,b),u,v)) ∧
    restore s x (prepare c s p x ((a,b),u,v)) = ((a,b),u,v) := by
  simp only [prepare]
  by_cases hr : Ready c s p a b
  · simp only [ite_eq_left hr,offered_direct,restore]
    exact ⟨⟨hr,hm,hd⟩,trivial⟩
  rw [ite_eq_right hr]
  obtain ⟨rfl,hb,hb'⟩ := (waiting hp hx).mp ⟨hm,hr⟩
  obtain ⟨hu,hv,hd⟩ := mem_draw.mp hd
  have hs : u ∈ s → owner s p u = u := fun h ↦ owner_old hp h
  split
  · split
    · rw [offered_via hp]
      exact ⟨⟨‹_›,hu,by tauto,hb,rfl⟩,rfl⟩
    · rw [offered_same hp]
      simp only [restore,Ready] at *
      cases h : c a <;> grind
  · rw [offered_same hp]
    simp only [restore,Ready] at *
    cases h : c a <;> grind

lemma restore_ok (hp : Forest c s p) (hx : x ∈ s) {q : Packet V}
    (ho : Offered c s p x q) :
    let ((a,b),w) := restore s x q
    Mark c s p x a b ∧ w ∈ draw c s x ∧ prepare c s p x ((a,b),w) = q := by
  rcases q with ⟨k,⟨a,b⟩,u,v⟩
  have hs : b ∈ s → owner s p b = b := fun h ↦ owner_old hp h
  have ha : a ∈ s → owner s p a = a := fun h ↦ owner_old hp h
  cases k with
  | direct =>
    obtain ⟨hr,hm,hw⟩ := offered_direct.mp ho
    exact ⟨hm,hw,by simp [prepare,hr]⟩
  | via =>
    obtain ⟨hr,hc,hu,he,hv⟩ := (offered_via hp).mp ho
    subst v
    have hu' := owner_old hp hu
    obtain ⟨hm,hn⟩ := (waiting hp hx (a := x) (b := u)).mpr ⟨rfl,he,by rwa [hu']⟩
    refine ⟨hm,mem_draw.mpr ?_,?_⟩
    · unfold Ready at hr
      cases h : c x <;> grind
    · simp [prepare,hn,hu,hr,hc,hr.2.1]
  | same =>
    obtain ⟨hr,hc,he,hv⟩ := (offered_same hp).mp ho
    subst v
    have hu : u ∈ s → owner s p u = u := fun h ↦ owner_old hp h
    simp only [restore]
    split
    · rename_i h
      obtain ⟨hm,hn⟩ := (waiting hp hx (a := x) (b := u)).mpr ⟨rfl,he,by rw [hu h.2,he]⟩
      refine ⟨hm,mem_draw.mpr ?_,?_⟩
      · unfold Ready at hr
        cases e : c x <;> grind
      · simp only [prepare,ite_eq_right hn]
        unfold Ready at *
        cases e : c x <;> grind
    · obtain ⟨hm,hn⟩ := (waiting hp hx (a := x) (b := a)).mpr
        ⟨rfl,hc,hr.2.1.trans hc⟩
      refine ⟨hm,mem_draw.mpr ?_,?_⟩
      · unfold Ready at hr
        cases e : c x <;> grind
      · simp only [prepare,ite_eq_right hn]
        unfold Ready at *
        cases e : c x <;> grind

end BipartiteWalk
