module

public import MarkedPath.Optimum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkedPath
open Node

variable {V : Type}

variable [Fintype V] {H : Core V} {p q : Point V}

private theorem bZero (h : Feasible H p) (k : Feasible H q) (hm : Mid p q (test H))
    (e : Edge V) (he : e ∉ marks H) : p.b e = 0 := by
  have r := hm.2.1 e
  simp [test,he] at r
  linarith [(h.cost e).1,(k.cost e).1]

private theorem gZero (h : Feasible H p) (k : Feasible H q) (hm : Mid p q (test H))
    (e : Edge V) (he : e ∉ exits H) : p.g e = 0 := by
  have r := hm.2.2 e
  simp [test,he] at r
  linarith [(h.spend e).1,(k.spend e).1]

private theorem tight (h : Feasible H p) (k : Feasible H q) (hm : Mid p q (test H))
    (i j : Node V) (e : link H i j)
    (r : (test H).a j - (test H).a i = (test H).b (i,j) + (test H).g (i,j)) :
    p.a j - p.a i = p.b (i,j) + p.g (i,j) := by
  linarith only [h.row _ _ e,k.row _ _ e,hm.1 i,hm.1 j,hm.2.1 (i,j),hm.2.2 (i,j),r]

private theorem tied (h : Feasible H p) (k : Feasible H q) (hm : Mid p q (test H))
    (i j : Node V) (e : link H i j) (a : (test H).a i = (test H).a j)
    (b : (i,j) ∉ marks H) (g : (i,j) ∉ exits H) : p.a i = p.a j := by
  have r : (test H).a j - (test H).a i = (test H).b (i,j) + (test H).g (i,j) := by
    rw [a,sub_self];simp [test,b,g]
  have l := tight h k hm i j e r
  linarith only [l,bZero h k hm _ b,gZero h k hm _ g]

private theorem common (h : Feasible H p) (k : Feasible H q) (hm : Mid p q (test H)) :
    p.a K = p.a U ∧ p.a W = p.a U ∧ ∀ y, y ≠ H.z → p.a (O y) = p.a U := by
  have a := tied h k hm U (O H.a) rfl (by simp [test,H.az])
    (by simp [marks]) (by simp [exits])
  refine ⟨tied h k hm K U trivial (by simp [test]) (by simp [marks]) (by simp [exits]),
    (tied h k hm U W trivial (by simp [test]) (by simp [marks]) (by simp [exits])).symm, ?_⟩
  intro y hy
  by_cases ha : y = H.a
  · subst y;exact a.symm
  exact (tied h k hm (O y) (O H.a) (Or.inr (.inl ⟨ha,hy,rfl⟩))
    (by simp [test,hy,H.az]) (by simp [marks,hy]) (by simp [exits])).trans a.symm

private theorem gate (h : Feasible H p) (k : Feasible H q) (hm : Mid p q (test H)) :
    1/3 ≤ p.a U := by
  have small := (sum_le_univ_sum_of_nonneg (s := exits H)
    (fun e => (h.spend e).1)).trans h.budget
  simp [exits] at small
  obtain ⟨_,w,y⟩ := common h k hm
  linarith only [small,w,y _ H.dz,h.snk,h.row U T trivial,h.row W T trivial,
    h.row (O H.d) T rfl,bZero h k hm (U,T) (by simp [marks]),
    bZero h k hm (W,T) (by simp [marks]),bZero h k hm (O H.d,T) (by simp [marks])]

/-- The point is extreme by the midpoint criterion. See `thm:vertex`. -/
theorem extreme (V : Type) [Fintype V] (H : Core V) (p q : Point V)
    (h : Feasible H p) (k : Feasible H q) (hm : Mid p q (test H)) : p = test H := by
  have rev : Mid q p (test H) := by
    exact ⟨fun i => (add_comm _ _).trans (hm.1 i), fun e => (add_comm _ _).trans (hm.2.1 e),
      fun e => (add_comm _ _).trans (hm.2.2 e)⟩
  have pu : p.a U = 1/3 := by
    have u := hm.1 U
    simp [test] at u
    linarith [gate h k hm,gate k h rev]
  obtain ⟨pk,pw,py⟩ := common h k hm
  have ap : p.a = (test H).a := by
    funext i
    cases i with
    | S => simpa [test] using h.src
    | T => simpa [test] using h.snk
    | U => simpa [test] using pu
    | K => simpa [test] using pk.trans pu
    | W => simpa [test] using pw.trans pu
    | O y =>
      by_cases hy : y = H.z
      · have eq := hm.1 (O y)
        simp [test,hy] at eq
        subst y
        simp [test]
        linarith [(h.pot (O H.z)).1,(k.pot (O H.z)).1]
      · simpa [test,hy] using (py y hy).trans pu
  have bp : p.b = (test H).b := by
    funext e
    by_cases he : e ∈ marks H
    · have eq (i j : Node V) (r : link H i j) (u : (i,j) ∉ exits H)
          (a : (test H).a j - (test H).a i = (test H).b (i,j)) :
          p.b (i,j) = (test H).b (i,j) := by
        have t := tight h k hm i j r (by simpa [test,u] using a)
        rw [ap,gZero h k hm _ u] at t
        linarith
      simp only [marks,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> apply eq <;> norm_num [link,aug,H.out,exits,test,marks,H.zx.symm]
    · simpa [test,he] using bZero h k hm e he
  have gp : p.g = (test H).g := by
    funext e
    by_cases he : e ∈ exits H
    · have eq (i j : Node V) (r : link H i j)
          (a : (test H).a j - (test H).a i = (test H).b (i,j) + (test H).g (i,j)) :
          p.g (i,j) = (test H).g (i,j) := by
        have t := tight h k hm i j r a
        rw [ap,bp] at t
        linarith
      simp only [exits,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> apply eq <;> norm_num [link,test,marks,exits,H.dz]
    · simpa [test,he] using gZero h k hm e he
  show Point.mk p.a p.b p.g = Point.mk (test H).a (test H).b (test H).g
  rw [ap,bp,gp]

end MarkedPath
