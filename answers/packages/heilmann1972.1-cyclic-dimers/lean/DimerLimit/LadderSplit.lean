module

public import DimerLimit.LadderGraph

@[expose] public section

open Finset

namespace DimerLimit.Ladder

variable {h i : ℕ} {s : Bool} {M N : Edges ℕ} {e : Finset ℕ}

def prev (h : ℕ) (N : Edges ℕ) := inside N (block h)

theorem old (hn : N ∈ ensemble (graph (h+1))) : prev h N ∈ ensemble (graph h) := by
  obtain ⟨sub,p⟩ := mem_ensemble.mp hn
  refine mem_ensemble.mpr ⟨?_,p.subset inside_subset⟩
  intro e he
  obtain ⟨en,be⟩ := mem_inside.mp he
  have g := sub en
  rw [graph_next,mem_union] at g
  exact g.elim id (fun a => (stage_fresh a be).elim)

theorem prev_sub (h : ℕ) (N : Edges ℕ) : prev h N ⊆ N := inside_subset

theorem prev_inside {S : Finset ℕ} (bk : S ⊆ block h) (N : Edges ℕ) :
    inside N S = inside (prev h N) S := by
  ext e
  simp only [prev,mem_inside]
  exact ⟨fun f => ⟨⟨f.1,f.2.trans bk⟩,f.2⟩,fun f => ⟨f.1.1,f.2⟩⟩

theorem extensions (hn : N ∈ ensemble (graph (h+1))) : N \ prev h N ⊆ stage h := by
  intro e he
  obtain ⟨en,out⟩ := mem_sdiff.mp he
  have g := (mem_ensemble.mp hn).1 en
  rw [graph_next,mem_union] at g
  exact g.resolve_left fun eg => out (mem_inside.mpr ⟨en,graph_sub eg⟩)

theorem insert_size (hm : M ∈ ensemble (graph h)) (he : e ∈ stage h) :
    #(insert e M) = #M + 1 :=
  card_insert_of_notMem (fresh_edge he (mem_ensemble.mp hm).1)

def double (h : ℕ) (M : Edges ℕ) := insert (rail h true) (insert (rail h false) M)

theorem double_size (hm : M ∈ ensemble (graph h)) : #(double h M) = #M + 2 := by
  have a : rail h true ∉ insert (rail h false) M := by
    simp only [mem_insert]
    exact not_or.mpr ⟨rail_ne h true,fresh_edge (rail_mem h true) (mem_ensemble.mp hm).1⟩
  rw [double,card_insert_of_notMem a,insert_size hm (rail_mem _ _)]

theorem extension_cases (hn : N ∈ ensemble (graph (h+1))) :
    N = prev h N ∨ N = insert (rung h) (prev h N) ∨
    (∃ s, N = insert (rail h s) (prev h N)) ∨ N = double h (prev h N) := by
  have eq (e : Finset ℕ) : e ∈ N ↔ e ∈ prev h N ∨
      e = rung h ∧ rung h ∈ N ∨ e = rail h false ∧ rail h false ∈ N ∨
      e = rail h true ∧ rail h true ∈ N := by
    refine ⟨fun en => ?_,?_⟩
    · by_cases a : e ∈ prev h N
      · exact Or.inl a
      have b := extensions hn (mem_sdiff.mpr ⟨en,a⟩)
      simp only [stage,mem_insert,mem_singleton] at b
      rcases b with rfl|rfl|rfl <;> simp [en]
    · rintro (f|⟨rfl,f⟩|⟨rfl,f⟩|⟨rfl,f⟩)
      · exact prev_sub _ _ f
      all_goals exact f
  by_cases a : rung h ∈ N
  · have no (s : Bool) : rail h s ∉ N :=
      fun f => rung_rail_ne h s ((mem_ensemble.mp hn).2 _ a _ f _ (rung_tip _ s) (by simp [rail]))
    refine Or.inr (Or.inl ?_)
    ext e
    rw [eq]
    simp [a,no,or_comm]
  by_cases b : rail h false ∈ N
  · by_cases c : rail h true ∈ N
    · refine Or.inr (Or.inr (Or.inr ?_))
      ext e
      rw [eq]
      simp [double,a,b,c,or_comm,or_assoc]
    · refine Or.inr (Or.inr (Or.inl ⟨false,?_⟩))
      ext e
      rw [eq]
      simp [a,b,c,or_comm]
  by_cases c : rail h true ∈ N
  · refine Or.inr (Or.inr (Or.inl ⟨true,?_⟩))
    ext e
    rw [eq]
    simp [a,b,c,or_comm]
  · left
    ext e
    rw [eq]
    simp [a,b,c]

theorem full_cases (hn : N ∈ ensemble (graph (h+1))) (full : #N = h+1) :
    (N = insert (rung h) (prev h N) ∧ #(prev h N) = h) ∨
    (∃ s, N = insert (rail h s) (prev h N) ∧ #(prev h N) = h) ∨
    (N = double h (prev h N) ∧ #(prev h N) + 1 = h) := by
  have hm := old hn
  rcases extension_cases hn with eq|eq|⟨s,eq⟩|eq
  · have c := card_le hm
    have w := congrArg Finset.card eq
    omega
  · have c := congrArg Finset.card eq
    rw [insert_size hm (rung_mem _)] at c
    exact Or.inl ⟨eq,by omega⟩
  · have c := congrArg Finset.card eq
    rw [insert_size hm (rail_mem _ _)] at c
    exact Or.inr (Or.inl ⟨s,eq,by omega⟩)
  · have c := congrArg Finset.card eq
    rw [double_size hm] at c
    exact Or.inr (Or.inr ⟨eq,by omega⟩)

theorem active (hn : N ∈ ensemble (graph (h+1))) (full : #N = h+1)
    (hole : free N (tip (h+1) s)) :
    N = insert (rail h (!s)) (prev h N) ∧ #(prev h N) = h ∧ free (prev h N) (tip h (!s)) := by
  have no : rail h s ∉ N := fun e => hole _ e (by simp [rail])
  rcases full_cases hn full with ⟨eq,_⟩|⟨t,eq,c⟩|⟨eq,_⟩
  · exact (hole (rung h) (by rw [eq]; simp) (rung_tip _ _)).elim
  · have ne : t ≠ s := by
      rintro rfl
      exact no (by rw [eq]; simp)
    have ts : t = !s := by cases t <;> cases s <;> trivial
    subst t
    refine ⟨eq,c,?_⟩
    intro e hem hx
    have f : rail h (!s) ∈ N := by rw [eq]; simp
    have ee := (mem_ensemble.mp hn).2 _ (prev_sub _ _ hem) _ f _ hx (by simp [rail])
    exact fresh_edge (rail_mem h (!s)) (mem_ensemble.mp (old hn)).1 (ee ▸ hem)
  · apply (no _).elim
    rw [eq]
    cases s <;> simp [double]

theorem active_unique (hm : M ∈ ensemble (graph h)) (hn : N ∈ ensemble (graph h))
    (fm : #M = h) (fn : #N = h) (um : free M (tip h s)) (un : free N (tip h s)) : M = N := by
  induction h generalizing M N s with
  | zero => rw [card_eq_zero.mp fm,card_eq_zero.mp fn]
  | succ h ih =>
    obtain ⟨em,cm,am⟩ := active hm fm um
    obtain ⟨en,cn,an⟩ := active hn fn un
    exact em.trans ((congrArg (insert (rail h (!s))) (ih (old hm) (old hn) cm cn am an)).trans en.symm)

def Both (h : ℕ) (N : Edges ℕ) := ∀ s, ¬ free N (tip h s)

theorem sealed (hn : N ∈ ensemble (graph (h+1))) (full : #N = h+1) (b : Both (h+1) N) :
    N = if #(prev h N) = h then insert (rung h) (prev h N) else double h (prev h N) := by
  rcases full_cases hn full with ⟨eq,c⟩|⟨s,eq,c⟩|⟨eq,c⟩
  · rw [ite_eq_left c]
    exact eq
  · refine (b (!s) ?_).elim
    intro e he hx
    rw [eq,mem_insert] at he
    rcases he with rfl|he
    · simp only [rail,mem_insert,mem_singleton] at hx
      rcases hx with a|a
      · exact tip_fresh h (!s) (a.symm ▸ tip_mem h s)
      · exact tips_ne h s a.symm
    · exact tip_free (mem_ensemble.mp (old hn)).1 (!s) _ he hx
  · rw [ite_eq_right (by omega)]
    exact eq

end DimerLimit.Ladder
