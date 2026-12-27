module

public import MatchingRatio.Component

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {i j : V}

/-- The exterior partner is recorded as x itself when x is already free. -/
def Ready (M : Edges V) (x i : V) : Prop := (x = i ∧ free M x) ∨ (x ≠ i ∧ {x,i} ∈ M)

variable {F : Edges V}

def Contact (G F : Edges V) (A : Finset V) (x i : V) : Prop :=
  (x = i ∧ x ∈ A) ∨ ({x,i} ∈ G ∧ {x,i} ∉ F ∧ x ∉ A ∧ i ∉ A)

theorem expose (g : Pairs G) (n : N ∈ states G A) (f : free (N ∩ F) x) :
    ∃ i, Ready N x i ∧ Contact G F A x i ∧ free (N ∩ F) i := by
  by_cases xs : x ∈ A
  · exact ⟨x,.inl ⟨rfl,(state_free n _).mpr xs⟩,.inl ⟨rfl,xs⟩,f⟩
  have p := (state_free n x).not.mpr xs
  unfold free at p
  push Not at p
  obtain ⟨e,he,xe⟩ := p
  have z : e ∉ F := fun a => f _ (mem_inter.mpr ⟨he,a⟩) xe
  obtain ⟨i,ie,neq⟩ : ∃ i ∈ e, x ≠ i := by
    by_contra! no
    have sub : e ⊆ {x} := fun i a => mem_singleton.mpr (no i a).symm
    have k := card_le_card sub
    rw [g _ (state_sub n he),card_singleton] at k
    omega
  have eq := g.eq (state_sub n he) neq xe ie
  have ia : i ∉ A := fun t => (state_free n i).mpr t _ he ie
  refine ⟨i,.inr ⟨neq,eq.symm ▸ he⟩,.inr ⟨eq.symm ▸ state_sub n he,eq.symm ▸ z,xs,ia⟩,?_⟩
  intro a ha it
  have un := state_mat n a (mem_inter.mp ha).1 e he i it ie
  exact z (un ▸ (mem_inter.mp ha).2)

theorem Ready.erase (n : N ∈ states G A) (r : Ready N x i) :
    N.erase {x,i} ∈ states G (A ∪ {x,i}) := by
  rcases r with ⟨rfl,f⟩|⟨ne,e⟩
  · have no : ({x,x} : Finset V) ∉ N := fun en => f _ en (by simp)
    have sub : ({x,x} : Finset V) ⊆ A := by simp [(state_free n _).mp f]
    rwa [erase_eq_of_notMem no,union_eq_left.mpr sub]
  exact erase_state n e

theorem Ready.left_inv (r : Ready N x i) :
    (if x = i then N.erase {x,i} else insert {x,i} (N.erase {x,i})) = N := by
  rcases r with ⟨rfl,f⟩|⟨ne,e⟩
  · have no : ({x,x} : Finset V) ∉ N := fun en => f _ en (by simp)
    rw [ite_eq_left rfl,erase_eq_of_notMem no]
  simp [ne,e]

theorem Ready.next (r : Ready N y j) (no : ({y,j} : Finset V) ≠ E) :
    Ready (N.erase E) y j := by
  rcases r with ⟨h,f⟩|⟨ne,a⟩
  · exact .inl ⟨h,fun _ m => f _ ((mem_erase.mp m).2)⟩
  exact .inr ⟨ne,mem_erase.mpr ⟨no,a⟩⟩

theorem Model.drop (h : Model G b K) (n : N ∈ states G A) (r : Ready N x i) :
    wt G b N ≤ K * wt G b (N.erase {x,i}) := by
  have p := h.wt_nn (state_ens (r.erase n))
  rcases r with ⟨rfl,f⟩|⟨ne,e⟩
  · have no : ({x,x} : Finset V) ∉ N := fun en => f _ en (by simp)
    rw [erase_eq_of_notMem no]
    exact le_mul_of_one_le_left (h.wt_nn (state_ens n)) h.one
  rw [erase_wt G b e]
  exact mul_le_mul_of_nonneg_right (h.upper _ (state_sub n e)) p

theorem distinct_partners (n : Matching N) (ne : x ≠ y)
    (r : Ready N x i) (s : Ready N y j) : i ≠ j := by
  rintro rfl
  rcases r with ⟨rfl,f⟩|⟨a,e⟩ <;> rcases s with ⟨eq,t⟩|⟨p,w⟩
  · exact ne eq.symm
  · exact f _ w (by simp)
  · exact t _ e (by simp [eq])
  have k := n _ e _ w i (by simp) (by simp)
  have xe : x ∈ ({y,i} : Finset V) := k ▸ mem_insert_self x ({i} : Finset V)
  simp [ne,a] at xe

def prune (N : Edges V) (x y i j : V) := (N.erase {x,i}).erase {y,j}

def markedSet (A : Finset V) (x y i j : V) := (A ∪ {x,i}) ∪ {y,j}

theorem prune_state (n : N ∈ states G A) (r : Ready N x i) (s : Ready N y j) :
    prune N x y i j ∈ states G (markedSet A x y i j) := by
  by_cases de : ({y,j} : Finset V) = {x,i}
  · simpa only [prune,markedSet,de,erase_idem,union_self,union_assoc] using r.erase n
  exact (s.next de).erase (r.erase n)

theorem Ready.inject (r : Ready N x i) (s : Ready M x i)
    (e : N.erase {x,i} = M.erase {x,i}) : N = M := by
  have a := r.left_inv
  rw [e] at a
  exact a.symm.trans s.left_inv

theorem prune_inj (r : Ready N x i) (s : Ready N y j) (t : Ready M x i) (w : Ready M y j)
    (eq : prune N x y i j = prune M x y i j) : N = M := by
  by_cases de : ({y,j} : Finset V) = {x,i}
  · exact r.inject t (by simpa only [prune,de,erase_idem] using eq)
  exact r.inject t ((s.next de).inject (w.next de) eq)

theorem Model.prune_wt (h : Model G b K) (n : N ∈ states G A)
    (r : Ready N x i) (s : Ready N y j) :
    wt G b N ≤ K^2 * wt G b (prune N x y i j) := by
  rw [sq,mul_assoc]
  by_cases de : ({y,j} : Finset V) = {x,i}
  · simp only [prune,de,erase_idem]
    exact (h.drop n r).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (h.wt_nn (state_ens (r.erase n))) h.one) h.pos.le)
  exact (h.drop n r).trans (mul_le_mul_of_nonneg_left
    (h.drop (r.erase n) (s.next de)) h.pos.le)

theorem same_edge (n : Matching N) (ne : x ≠ y)
    (r : Ready N x i) (s : Ready N y j) (yi : y = i) : x = j := by
  subst i
  rcases r with ⟨p,_⟩|⟨_,a⟩
  · exact (ne p).elim
  rcases s with ⟨_,f⟩|⟨_,d⟩
  · exact (f _ a (by simp)).elim
  have eq := n _ a _ d y (by simp) (by simp)
  have m : x ∈ ({y,j} : Finset V) := eq ▸ mem_insert_self x ({y} : Finset V)
  simpa [ne] using m

end MatchingRatio
