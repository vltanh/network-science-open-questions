module

public import MatchingRatio.Boundary

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {i j : V} {F : Edges V}

theorem prune_pick (m : M ∈ states G ∅) (n : N ∈ states G A)
    (r : Ready N x i) (s : Ready N y j)
    (fi : free (N ∩ F) i) (fj : free (N ∩ F) j)
    (xs : x ∈ S) (ys : y ∈ S)
    (cl : Closed (M ∩ F ∪ N ∩ F) S)
    (fm : ∀ t ∈ S, ¬free (M ∩ F) t) (fn : ∀ t ∈ S, free (N ∩ F) t ↔ t ∈ ({x,y} : Finset V)) :
    Pick (M ∪ prune N x y i j) (markedSet A x y i j) {x,y} := by
  let D := markedSet A x y i j
  have pn := prune_state n r s
  have l : prune N x y i j ⊆ N := (erase_subset _ _).trans (erase_subset _ _)
  have marked : D ∩ S = {x,y} := by
    ext t
    rw [mem_inter]
    constructor
    · rintro ⟨hd,ht⟩
      simp only [D,markedSet,mem_union,mem_insert,mem_singleton] at hd
      rcases hd with ((h|h|h)|h|h)
      · exact (fn _ ht).mp (fun e he => (state_free n _).mpr h _ (inter_subset_left he))
      · simp [h]
      · exact (fn _ ht).mp (h.symm ▸ fi)
      · simp [h]
      · exact (fn _ ht).mp (h.symm ▸ fj)
    intro ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with p|p <;> subst t
    · simp [D,markedSet,xs]
    simp [D,markedSet,ys]
  refine ⟨S,?_,marked⟩
  intro e he t te ts
  rcases mem_union.mp he with a|a
  · have z := fm t ts
    unfold free at z
    push Not at z
    obtain ⟨f,hf,tf⟩ := z
    have eq := state_mat m _ a _ (inter_subset_left hf) t te tf
    exact cl _ (mem_union_left _ (eq.symm ▸ hf)) t te ts
  have z : ¬ free (N ∩ F) t := by
    intro ft
    have md : t ∈ D ∩ S := marked.symm ▸ (fn t ts).mp ft
    exact ((state_free pn _).mpr (mem_inter.mp md).1) _ a te
  unfold free at z
  push Not at z
  obtain ⟨f,hf,tf⟩ := z
  have eq := state_mat n _ (l a) _ (inter_subset_left hf) t te tf
  exact cl _ (mem_union_right _ (eq.symm ▸ hf)) t te ts

variable [Fintype V]

structure Good (G F : Edges V) (A : Finset V) (x y i j : V) : Prop where
  ne : x ≠ y
  diff : i ≠ j
  joined : y ∈ cluster F x
  left : Contact G F A x i
  right : Contact G F A y j
  chord : y = i ↔ x = j

def Witness (A : Finset V) (x y i j : V) (p : Edges V × Edges V) :=
  Ready p.2 x i ∧ Ready p.2 y j ∧
    Pick (p.1 ∪ prune p.2 x y i j) (markedSet A x y i j) {x,y}

theorem witness (g : Pairs G) (sub : F ⊆ G) (m : M ∈ states G ∅) (n : N ∈ states G A)
    (s : #(N ∩ F) < #(M ∩ F)) :
    ∃ x y i j, Good G F A x y i j ∧ Witness A x y i j (M,N) := by
  obtain ⟨S,x,y,xs,ys,ne,conn,cl,fm,fn⟩ :=
    component_pair (g.subset sub) (state_ens m) (state_ens n) s
  obtain ⟨i,r,c,fi⟩ := expose g n ((fn x xs).mpr (by simp))
  obtain ⟨j,t,d,fj⟩ := expose g n ((fn y ys).mpr (by simp))
  have chord : y = i ↔ x = j := ⟨same_edge (state_mat n) ne r t,same_edge (state_mat n) ne.symm t r⟩
  exact ⟨x,y,i,j,⟨ne,distinct_partners (state_mat n) ne r t,conn,c,d,chord⟩,
    r,t,prune_pick m n r t fi fj xs ys cl fm fn⟩

end MatchingRatio
