module

public import ExactSwitch.Move

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

/-- A change of representative is allowed before and after the switch. -/
def UnlabelledStep (l : Bool) (k : ℕ) (G H : Graph V) : Prop :=
  ∃ p q, relabel G p = relabel H q ∨ Step l k (relabel G p) (relabel H q)

omit [DecidableEq V] [Fintype V] in
private lemma transport {A B : Finset V} (p : Equiv.Perm V) (s : Shores G A B)
    (e : ∀ i j, H (p i) (p j) = G i j) :
    Shores H (A.map p.toEmbedding) (B.map p.toEmbedding) := by
  refine ⟨s.left.map, s.right.map, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x u v
    obtain ⟨a,ha,rfl⟩ := mem_map.mp u
    obtain ⟨b,hb,k⟩ := mem_map.mp v
    exact s.ne ha hb (p.injective k).symm
  · intro x u y v
    obtain ⟨a,ha,rfl⟩ := mem_map.mp u
    obtain ⟨b,hb,rfl⟩ := mem_map.mp v
    exact (e a b).trans (s.sep a ha b hb)

omit [DecidableEq V] in
theorem Exact.relabelled (x : Exact G k) (p : Equiv.Perm V) : Exact (relabel G p) k := by
  obtain ⟨⟨A,B,s,z⟩,m⟩ := x
  constructor
  · have v := transport (H := relabel G p) p.symm s (by simp [relabel])
    exact ⟨_,_,v,by simpa using z⟩
  · intro U W h
    simpa using m _ _ (transport (H := G) p h (fun _ _ ↦ rfl))

omit [DecidableEq V] [Fintype V] in
theorem Valid.relabelled (g : Valid l G) (p : Equiv.Perm V) : Valid l (relabel G p) :=
  ⟨fun i j ↦ g.symm (p i) (p j), fun i ↦ g.diag (p i)⟩

theorem Step.relabelled (s : Step l k G H) (p : Equiv.Perm V) :
    Step l k (relabel G p) (relabel H p) := by
  obtain ⟨g,x,h,y,a,b,c,d,f,sw⟩ := s
  refine ⟨g.relabelled p, x.relabelled p, h.relabelled p, y.relabelled p,
    p.symm a,p.symm b,p.symm c,p.symm d,?_,?_⟩
  · simpa [Four] using f
  · intro i j
    simpa [relabel, edge, p.eq_symm_apply] using sw (p i) (p j)

/-- An unlabelled path lifts from any fixed labelling to some labelling of
    the destination. -/
theorem lift_path (w : Relation.ReflTransGen (UnlabelledStep l k) G H) :
    ∃ p, Walk l k G (relabel H p) := by
  induction w with
  | refl => exact ⟨Equiv.refl V,Relation.ReflTransGen.refl⟩
  | @tail X Y _ s ih =>
    obtain ⟨p,u⟩ := ih
    obtain ⟨r,t,v⟩ := s
    let q := p.trans r.symm
    have fix : relabel (relabel X r) q = relabel X p := by
      funext i j
      simp [q,relabel]
    refine ⟨q.trans t,?_⟩
    change Walk l k G (relabel (relabel Y t) q)
    rcases v with v | v
    · rw [← v,fix]
      exact u
    · have z := v.relabelled q
      rw [fix] at z
      exact Relation.ReflTransGen.tail u z

theorem Obstruction.unlabelled (b : Obstruction l G H) :
    ¬ Relation.ReflTransGen (UnlabelledStep l 1) G H := by
  intro w
  obtain ⟨p,x⟩ := lift_path w
  exact b.separated p x

end ExactSwitch
