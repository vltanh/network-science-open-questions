module

public import ShoreMatch.Improve

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ShoreMatch

variable {V I C E A : Type}

private inductive Follow (f : Ends I → Ends I) : Ends I → Ends I → Prop
  | stop (u) : Follow f u u
  | step {u v} : f u ≠ u → Follow f (opp (f u)) v → Follow f u v

variable {R : Ends I → Ends I → Prop} {f : Ends I → Ends I}

private lemma Follow.append {u v w}
    (p : Follow f u v) (q : Follow f v w) : Follow f u w := by
  induction p with
  | stop _ => exact q
  | step h _ ih => exact .step h (ih q)

private lemma Follow.rev (hf : Matching (Link R) f) {u v}
    (p : Follow f u v) : Follow f (opp v) (opp u) := by
  induction p with
  | stop _ => exact .stop _
  | @step u v h _ ih =>
    rw [opp_opp] at ih
    refine ih.append (.step (fun e => h (e.symm.trans (hf.1 u))) ?_)
    rw [hf.1 _]
    exact .stop _

private lemma Follow.before (ho : Ordered R) (hf : Matching (Link R) f) {u v}
    (p : Follow f u v) : u = v ∨ R u v := by
  induction p with
  | stop _ => exact Or.inl rfl
  | @step u v h _ ih =>
    right
    rcases ih with h'|h'
    · exact h' ▸ hf.2 u h
    exact ho.2.1 _ _ _ (hf.2 u h) h'

private lemma Follow.compare {u v w}
    (p : Follow f u v) (q : Follow f u w) : Follow f v w ∨ Follow f w v := by
  induction p with
  | stop _ => exact Or.inl q
  | step h r ih =>
    cases q with
    | stop _ => exact Or.inr (.step h r)
    | step _ t => exact ih t

private lemma Follow.finalEq {u v} (p : Follow f u v) (h : f u = u) : u = v := by
  cases p with
  | stop _ => rfl
  | step t _ => exact (t h).elim

private lemma terminal [Fintype I] (ho : Ordered R) (hf : Matching (Link R) f) (u) :
    ∃ v, Follow f u v ∧ f v = v := by
  let S := univ.filter (Follow f u)
  obtain ⟨v,hv,m⟩ := S.exists_min_image (fun z => #(univ.filter (R z)))
    ⟨u,mem_filter.mpr ⟨mem_univ _,.stop u⟩⟩
  have p := (mem_filter.mp hv).2
  refine ⟨v,p,?_⟩
  by_contra n
  have t : Follow f u (opp (f v)) := p.append (.step n (.stop _))
  exact (not_lt_of_ge (m _ (mem_filter.mpr ⟨mem_univ _,t⟩))) (height_drop ho (hf.2 v n))

/-- Any legal exposed labels produce paired occurrences with separated nonspecial marks. See `lem:decode`. -/
theorem decode (V I C : Type) [Fintype I] (c : I → C) (r : I → Prop)
    (P : I → V → Prop) (hp : Pieces c r P) (R : Ends I → Ends I → Prop)
    (ho : Ordered R) (hc : Compatible c r P R)
    (f : Ends I → Ends I) (hf : Matching (Link R) f) (y : Ends I → V)
    (hy : ∀ u ∈ Exposed f, Shore c P u (y u)) :
    ∃ h a, Routed c r P (Exposed f) h y a := by
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice (terminal ho hf)
  have last (s) : a s ∈ Exposed f := (exposed_iff _ _).mpr (ha s).2
  have fixed (s) (h : s ∈ Exposed f) : a s = s :=
    ((ha s).1.finalEq ((exposed_iff _ _).mp h)).symm
  have same {s t} (p : Follow f s t) : a s = a t := by
    rcases (ha s).1.compare (p.append (ha t).1) with h|h
    · exact h.finalEq (ha s).2
    exact (h.finalEq (ha t).2).symm
  let h (s) := a (opp s)
  have rev (s) : a (opp s) = h (a s) := (same ((ha s).1.rev hf)).symm
  have inside (s) : Shore c P s (y (a s)) := by
    have k := hy _ (last s)
    rcases (ha s).1.before ho hf with e|e
    · exact Eq.mpr (congrArg (fun z => Shore c P z (y (a s))) e) k
    exact hc.1 s (a s) e _ k
  refine ⟨h,a,?_,fun s => ⟨last s,rev s,inside s⟩,?_⟩
  · intro u hu
    have flip : h (h u) = u := by
      change h (a (opp u)) = u
      rw [← rev,opp_opp,fixed u hu]
    have ne : y u ≠ y (h u) := by
      intro e
      exact shore_disjoint hp u (y (h u)) (e ▸ hy u hu) (inside (opp u))
    exact ⟨last _,flip,fun e => ne (congrArg y e.symm),ne⟩
  intro s t e
  have p := (ha s).1.rev hf
  have q := (ha t).1.rev hf
  rw [e] at p
  rcases p.compare q with b|b
  · rcases b.before ho hf with d|d
    · have eq := congrArg Prod.fst d
      exact fun n => n.1 eq
    exact hc.2.1 (opp s) (opp t) d
  rcases b.before ho hf with d|d
  · have eq := congrArg Prod.fst d.symm
    exact fun n => n.1 eq
  exact fun n => hc.2.1 _ _ d ⟨n.1.symm,Eq.symm n.2.1,n.2.2.2,n.2.2.1⟩

end ShoreMatch
