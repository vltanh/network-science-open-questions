module

public import DimerLimit.Delete

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

variable {x : Finset V → ℝ} {L : Finset V}

noncomputable def slack (G : Edges V) (x : Finset V → ℝ) (v : V) :=
  1 - ∑ e ∈ incident G v, x e

noncomputable def crossing (x : Finset V → ℝ) (e S : Finset V) :=
  if #(e ∩ S) = 1 then x e else 0

noncomputable def defect (G : Edges V) (x : Finset V → ℝ) (S : Finset V) :=
  (∑ v ∈ S, slack G x v) + ∑ e ∈ G, crossing x e S

theorem cut_submodular (c : #e = 2) (h : 0 ≤ x e) (S L : Finset V) :
    crossing x e (S ∪ L) + crossing x e (S ∩ L) ≤ crossing x e S + crossing x e L := by
  obtain ⟨u,v,n,rfl⟩ := card_eq_two.mp c
  unfold crossing
  by_cases a : u ∈ S <;> by_cases b : v ∈ S <;> by_cases d : u ∈ L <;> by_cases f : v ∈ L <;>
    simp [insert_inter_of_mem,insert_inter_of_notMem,
      singleton_inter_of_notMem,a,b,d,f,n,h]

theorem cut_posimodular (c : #e = 2) (h : 0 ≤ x e) (S L : Finset V) :
    crossing x e (S \ L) + crossing x e (L \ S) ≤ crossing x e S + crossing x e L := by
  obtain ⟨u,v,n,rfl⟩ := card_eq_two.mp c
  unfold crossing
  by_cases a : u ∈ S <;> by_cases b : v ∈ S <;> by_cases d : u ∈ L <;> by_cases f : v ∈ L <;>
    simp [insert_inter_of_mem,insert_inter_of_notMem,
      singleton_inter_of_notMem,a,b,d,f,n,h]

theorem defect_submodular (g : Pairs G) (hx : ∀ e ∈ G, 0 ≤ x e) (S L : Finset V) :
    defect G x (S ∪ L) + defect G x (S ∩ L) ≤ defect G x S + defect G x L := by
  unfold defect
  rw [add_add_add_comm, sum_union_inter, ← sum_add_distrib,add_add_add_comm
    (∑ v ∈ S, _),← sum_add_distrib]
  exact add_le_add_right (sum_le_sum (fun e h => cut_submodular (g e h) (hx e h) _ _)) _

theorem defect_posimodular (g : Pairs G) (hx : ∀ e ∈ G, 0 ≤ x e)
    (hs : ∀ v, 0 ≤ slack G x v) (S L : Finset V) :
    defect G x (S \ L) + defect G x (L \ S) ≤ defect G x S + defect G x L := by
  unfold defect
  rw [add_add_add_comm,← sum_add_distrib,add_add_add_comm (∑ v ∈ S, _),← sum_add_distrib]
  have d (S L : Finset V) : (∑ v ∈ S \ L, slack G x v) ≤ ∑ v ∈ S, slack G x v :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun v _ _ => hs v)
  exact add_le_add (add_le_add (d _ _) (d _ _))
    (sum_le_sum (fun e h => cut_posimodular (g e h) (hx e h) _ _))

theorem crossing_formula (x : Finset V → ℝ) (c : #e = 2) (S : Finset V) :
    (#(e ∩ S) : ℝ) * x e = crossing x e S + 2 * (if e ⊆ S then x e else 0) := by
  have le := card_le_card (inter_subset_left (s₁ := e) (s₂ := S))
  by_cases sub : e ⊆ S
  · simp [crossing,sub,c]
  have lt : #(e ∩ S) < 2 := by
    by_contra! h
    have eq := eq_of_subset_of_card_le inter_subset_left (c.le.trans h)
    exact sub (eq ▸ inter_subset_right (s₁ := e) (s₂ := S))
  have split : #(e ∩ S) = 0 ∨ #(e ∩ S) = 1 := by omega
  rcases split with h|h <;> simp [sub,crossing,h]

theorem incidence_sum (x : Finset V → ℝ) (G : Edges V) (S : Finset V) :
    (∑ v ∈ S, ∑ e ∈ incident G v, x e) = ∑ e ∈ G, (#(e ∩ S) : ℝ) * x e := by
  simp only [incident,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  simp

theorem defect_eq (g : Pairs G) (x : Finset V → ℝ) (S : Finset V) :
    defect G x S = (#S : ℝ) - 2 * ∑ e ∈ inside G S, x e := by
  have h : ∑ e ∈ G, (#(e ∩ S) : ℝ) * x e =
      (∑ e ∈ G, crossing x e S) + 2 * ∑ e ∈ inside G S, x e := by
    rw [inside,sum_filter,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun e he => crossing_formula _ (g _ he) _)
  simp only [defect,slack,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,incidence_sum,h]
  ring

end DimerLimit
