module

public import ShoreMatch.Allocate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ShoreMatch

variable {V I C E A : Type}

lemma exposed_iff [Fintype A] (f : A → A) (u : A) :
    u ∈ Exposed f ↔ f u = u := by simp [Exposed]

variable {R : Ends I → Ends I → Prop} {a : Ends I → Ends E}

lemma height_drop [Fintype I] (ho : Ordered R) {u v} (h : R u v) :
    #(univ.filter (R v)) < #(univ.filter (R u)) := by
  apply card_lt_card
  have sub : univ.filter (R v) ⊆ univ.filter (R u) :=
    fun _ k => mem_filter.mpr ⟨mem_univ _,ho.2.1 _ _ _ h (mem_filter.mp k).2⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,
    fun k => ho.1 v (mem_filter.mp k).2⟩

private def Next (R : Ends I → Ends I → Prop) (a : Ends I → Ends E)
    (u v : Ends I) :=
  R u v ∧ a u = a v ∧ ∀ z, a u = a z → R u z → ¬ R z v

private lemma have_next [Fintype I] (ho : Ordered R) {u v}
    (h : R u v) (he : a u = a v) : ∃ w, Next R a u w := by
  let F := univ.filter fun z => R u z ∧ a u = a z
  obtain ⟨w,hw,hm⟩ := F.exists_max_image (fun z => #(univ.filter (R z)))
    ⟨v,mem_filter.mpr ⟨mem_univ _,h,he⟩⟩
  obtain ⟨d,e⟩ := (mem_filter.mp hw).2
  refine ⟨w,d,e,fun z hz r t => ?_⟩
  exact (not_lt_of_ge (hm z (mem_filter.mpr ⟨mem_univ _,r,hz⟩))) (height_drop ho t)

private lemma back (ho : Ordered R) (ha : ∀ s, a (opp s) = opp (a s)) {u v}
    (h : Next R a u v) : Next R a (opp v) (opp u) := by
  refine ⟨ho.2.2 _ _ h.1,by rw [ha,ha,h.2.1],?_⟩
  intro t ht d e
  apply h.2.2 (opp t)
  · rw [ha,← ht,ha,opp_opp,h.2.1]
  · simpa using ho.2.2 _ _ e
  simpa using ho.2.2 _ _ d

private lemma no_loop (ha : ∀ s, a (opp s) = opp (a s)) {u v}
    (h : Next R a u v) : opp v ≠ u := by
  rintro rfl
  have he := h.2.1
  rw [ha] at he
  have e := congrArg Prod.snd he
  cases t : (a v).2 <;> simp [opp,t] at e

/-- Encode an occurrence allocation by a matching with injectively labelled exposed slots. See `lem:encode`. -/
theorem encode (V I C E : Type) [Fintype I] (c : I → C) (r : I → Prop)
    (P : I → V → Prop) (R : Ends I → Ends I → Prop)
    (ho : Ordered R) (hc : Compatible c r P R)
    (x : Ends E → V) (a : Ends I → Ends E) (ha : Allocated c r P x a) :
    ∃ f, Matching (Link R) f ∧ Set.InjOn a (Exposed f) := by
  have single (s t) (h : a s = a t) : s = t ∨ R s t ∨ R t s := by
    have both (s) : Joins c P s (x (a s)) (x (opp (a s))) :=
      ⟨ha.2.1 s,by rw [← ha.1]; exact ha.2.1 _⟩
    have b := both s
    rw [h] at b
    exact hc.2.2 _ _ _ _ b (both t) (ha.2.2 _ _ h)
  have uniq {s u v} (h : Next R a s u) (k : Next R a s v) : u = v := by
    rcases single u v (h.2.1.symm.trans k.2.1) with p|p|p
    · exact p
    · exact (k.2.2 _ h.2.1 h.1 p).elim
    exact (h.2.2 _ k.2.1 k.1 p).elim
  let f := fun u => if h : ∃ v, Next R a u v then opp h.choose else u
  have step {u v} (h : Next R a u v) : f u = opp v := by
    have p : ∃ v, Next R a u v := ⟨v,h⟩
    simp only [f,dite_eq_left p]
    exact congrArg opp (uniq p.choose_spec h)
  have last {u v} (h : f u = u) (e : a u = a v) (r : R u v) : False := by
    obtain ⟨z,hz⟩ := have_next ho r e
    exact no_loop ha.1 hz ((step hz).symm.trans h)
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro u
    by_cases h : ∃ v, Next R a u v
    · obtain ⟨v,hv⟩ := h
      rw [step hv,step (back ho ha.1 hv),opp_opp]
    have eq : f u = u := by unfold f; rw [dite_eq_right h]
    rw [eq,eq]
  · intro u ne
    by_cases h : ∃ v, Next R a u v
    · obtain ⟨v,hv⟩ := h
      unfold Link
      rw [step hv,opp_opp]
      exact hv.1
    exact (ne (by unfold f; rw [dite_eq_right h])).elim
  intro s hs t ht e
  rcases single s t e with eq|gt|lt
  · exact eq
  · exact (last ((exposed_iff _ _).mp hs) e gt).elim
  exact (last ((exposed_iff _ _).mp ht) e.symm lt).elim

end ShoreMatch
