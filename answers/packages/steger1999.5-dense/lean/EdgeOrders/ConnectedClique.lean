module

public import EdgeOrders.Expansion
public import EdgeOrders.CircleCuts

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Circle


variable {n d : ℕ} {W : Type} {R : W → W → Prop} (e : Fin n ≃ W)

/-- Orient the edges by their labels. -/
def target (e : Fin n ≃ W) (R : W → W → Prop) : Finset (Fin n × Fin n) :=
  univ.filter fun a => a.1 < a.2 ∧ R (e a.1) (e a.2)

theorem target_simple : simple (target e R) := fun _ ha => (mem_filter.mp ha).2.1

private theorem incident_iff (a : Fin n × Fin n) (u : Fin n) :
    a ∈ incident (target e R) u ↔ a.1 < a.2 ∧ R (e a.1) (e a.2) ∧
      (a.1 = u ∨ a.2 = u) := by
  simp only [incident,target,mem_filter,mem_univ,true_and,and_assoc]

theorem target_degree [Fintype W] (hl : ∀ u, ¬R u u) (hs : ∀ u v, R u v → R v u)
    (u : Fin n) : degree (target e R) u = (neighbours R (e u)).card := by
  refine card_bij' (fun a _ => e (if a.1 = u then a.2 else a.1))
    (fun v _ => if u < e.symm v then (u,e.symm v) else (e.symm v,u)) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h,hr,hu⟩ := (incident_iff e a u).mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hu with rfl|rfl
    · rwa [ite_eq_left rfl]
    rw [ite_eq_right h.ne]
    exact hs _ _ hr
  · intro v hv
    have h := (mem_filter.mp hv).2
    have hn : u ≠ e.symm v := by
      intro h'
      rw [h',e.apply_symm_apply] at h
      exact hl _ h
    rw [incident_iff]
    split
    · simp [*, e.apply_symm_apply]
    simpa only [e.apply_symm_apply,or_true, and_true] using
      And.intro (show e.symm v < u by omega) (hs _ _ h)
  · intro a ha
    obtain ⟨h,_,hu⟩ := (incident_iff e a u).mp ha
    rw [e.symm_apply_apply]
    rcases hu with rfl|rfl
    · rw [ite_eq_left rfl,ite_eq_left h]
    rw [ite_eq_right h.ne,ite_eq_right h.not_gt]
  intro v _
  split <;> simp
  split
  · rename_i ha
    rw [←ha,e.apply_symm_apply]
  exact e.apply_symm_apply _

theorem target_robust (hd : d < n) (hs : ∀ u v, R u v → R v u) (h : solid R d) :
    robust (target e R) d := by
  refine ⟨by simpa using hd,?_⟩
  intro S hS f hf u hu v hv
  have hx (a b : Fin n) (ha : a ∉ S) (hb : b ∉ S) (hr : R (e a) (e b)) :
      f a = f b := by
    rcases lt_trichotomy a b with ht | rfl | ht
    · exact hf (a,b) (mem_filter.mpr ⟨mem_univ _,ht,hr⟩) ha hb
    · rfl
    exact (hf (b,a) (mem_filter.mpr ⟨mem_univ _,ht,hs _ _ hr⟩) hb ha).symm
  have hg (a : W) (ha : a ∉ S.image e) : e.symm a ∉ S := by
    intro h'
    exact ha (mem_image.mpr ⟨_,h',e.apply_symm_apply _⟩)
  have ht := h _ (card_image_le.trans_lt hS) (fun a => f (e.symm a))
    (fun a ha b hb hr => hx _ _ (hg a ha) (hg b hb) (by simpa using hr)) (e u)
    (by simpa using hu) (e v) (by simpa using hv)
  simpa using ht

theorem clique {V : Type} [Zero V] [Fintype V] {R : V → V → Prop}
    (g : Fin n ≃ Expanded R) (hr : ∀ u, (neighbours R u).card = d) :
    ∃ D : Finset (Fin n), D.card = d ∧ cliqueOn (target g (expand R)) D := by
  let label (i : Fan R) := g.symm (Sum.inl i)
  have hi : Function.Injective label := g.symm.injective.comp Sum.inl_injective
  refine ⟨univ.image label,?_,?_⟩
  · rw [card_image_of_injective _ hi, card_univ, fan_size hr]
  intro a h ha hb
  obtain ⟨i,_,hi⟩ := mem_image.mp ha
  obtain ⟨j,_,hj⟩ := mem_image.mp hb
  refine mem_filter.mpr ⟨mem_univ _,h,?_⟩
  have hij : i ≠ j := by
    intro he
    exact h.ne (hi.symm.trans ((congrArg label he).trans hj))
  rw [←hi,←hj]
  simpa [label,expand] using hij

theorem expanded_target {V : Type} [Zero V] [Fintype V] {R : V → V → Prop}
    (hd : d < n) (hn : n = d + (Fintype.card V - 1))
    (hl : ∀ u, ¬R u u) (hs : ∀ u v, R u v → R v u)
    (hr : ∀ u, (neighbours R u).card = d) (hc : solid R d) :
    ∃ G : Finset (Fin n × Fin n), simple G ∧ regular G d ∧ robust G d ∧
      ∃ D : Finset (Fin n), D.card = d ∧ cliqueOn G D := by
  let g : Fin n ≃ Expanded R :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,expanded_size hr,hn])
  refine ⟨target g (expand R),target_simple g,?_,?_,clique g hr⟩
  · intro u
    rw [target_degree g (expand_loopless hl) (expand_symmetric hs)]
    exact expanded_regular (hl 0) hs hr _
  exact target_robust g hd (expand_symmetric hs) (expanded_solid (hl 0) hs hr hc)

end Circle

open Circle in
/-- Expanding one vertex of a Harary graph produces a maximally connected target containing a d-clique. -/
theorem connectedClique (n d : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : Even (n*d)) :
    ∃ G : Finset (Fin n × Fin n), simple G ∧ regular G d ∧ robust G d ∧
      ∃ D : Finset (Fin n), D.card = d ∧ cliqueOn G D := by
  let m := n-d+1
  have hm : d < m := by unfold m; omega
  let : NeZero m := ⟨by omega⟩
  have hp : d%2=1 → m%2=0 := by
    rw [Nat.even_mul,Nat.even_iff,Nat.even_iff] at he
    unfold m
    omega
  let R := relation (m:=m) d
  have hr : ∀ u, (neighbours R u).card = d := ring_degree hd hm hp
  exact expanded_target (R:=R) (by omega)
    (by rw [Fintype.card_fin]; unfold m; omega) (loopless d) (symmetric d) hr
    (ring_solid hd hp)

end EdgeOrders
