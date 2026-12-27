module

public import DimerLimit.LadderCount

@[expose] public section

open Finset

namespace DimerLimit.Ladder

variable {h i x y : ℕ} {s : Bool} {M N : Edges ℕ} {e S : Finset ℕ} {a : ℝ}

theorem adjoin (p : Matching M) (f : ∀ x ∈ e, free M x) : Matching (insert e M) := by
  intro u hu v hv x xu xv
  rw [mem_insert] at hu hv
  rcases hu with rfl|hu <;> rcases hv with rfl|hv
  · rfl
  · exact (f x xu _ hv xv).elim
  · exact (f x xv _ hu xu).elim
  · exact p _ hu _ hv _ xu xv

theorem prev_id (hm : M ∈ ensemble (graph h)) : prev h M = M := by
  ext e
  rw [prev,mem_inside]
  exact ⟨And.left,fun he => ⟨he,graph_sub ((mem_ensemble.mp hm).1 he)⟩⟩

theorem prev_insert (he : e ∈ stage h) (M : Edges ℕ) :
    prev h (insert e M) = prev h M := by
  ext f
  simp only [prev,mem_inside,mem_insert]
  constructor
  · rintro ⟨rfl|w,g⟩
    · exact (stage_fresh he g).elim
    · exact ⟨w,g⟩
  · exact fun ⟨w,g⟩ => ⟨Or.inr w,g⟩

theorem restrict (hm : M ∈ ensemble (graph h)) (i : ℕ) : prev i M ∈ ensemble (graph i) := by
  obtain ⟨sub,p⟩ := mem_ensemble.mp hm
  refine mem_ensemble.mpr ⟨?_,p.subset (prev_sub _ _)⟩
  intro e he
  obtain ⟨em,bs⟩ := mem_inside.mp he
  obtain ⟨k,_,ek⟩ := mem_biUnion.mp (sub em)
  have lt : k < i := by
    by_contra! no
    exact stage_fresh ek (bs.trans (sub_block no))
  exact mem_biUnion.mpr ⟨k,mem_range.mpr lt,ek⟩

theorem keep (hm : M ∈ ensemble (graph h)) : M ∈ ensemble (graph (h+1)) :=
  mem_ensemble.mpr ⟨(mem_ensemble.mp hm).1.trans (sub_graph (Nat.le_succ h)),
    (mem_ensemble.mp hm).2⟩

theorem add_rung (hm : M ∈ ensemble (graph h)) :
    insert (rung h) M ∈ ensemble (graph (h+1)) := by
  refine mem_ensemble.mpr ⟨insert_subset (stage_mem (rung_mem _)) (mem_ensemble.mp (keep hm)).1,
    adjoin (mem_ensemble.mp hm).2 ?_⟩
  intro x hx
  obtain ⟨s,rfl⟩ := rung_tip_cases hx
  exact tip_free (mem_ensemble.mp hm).1 s

theorem add_rail (hm : M ∈ ensemble (graph h)) (f : free M (tip h s)) :
    insert (rail h s) M ∈ ensemble (graph (h+1)) := by
  refine mem_ensemble.mpr ⟨insert_subset (stage_mem (rail_mem _ _)) (mem_ensemble.mp (keep hm)).1,
    adjoin (mem_ensemble.mp hm).2 ?_⟩
  intro x hx
  simp [rail] at hx
  rcases hx with rfl|rfl
  · exact f
  · exact tip_free (mem_ensemble.mp hm).1 s

theorem add_double (hm : M ∈ ensemble (graph h)) (ph : 0 < h) (f : ∀ s, free M (tip h s)) :
    double h M ∈ ensemble (graph (h+1)) := by
  have a := add_rail hm (f false)
  refine mem_ensemble.mpr ⟨insert_subset (stage_mem (rail_mem _ _)) (mem_ensemble.mp a).1,
    adjoin (mem_ensemble.mp a).2 ?_⟩
  intro x hx e he xe
  rw [mem_insert] at he
  rcases he with rfl|he
  · simp [rail,tip] at hx xe
    omega
  · simp [rail] at hx
    rcases hx with rfl|rfl
    · exact f true e he xe
    · exact tip_free (mem_ensemble.mp hm).1 true e he xe

structure Opt (a : ℝ) (h x : ℕ) (M : Edges ℕ) : Prop where
  feasible : M ∈ ensemble (graph h)
  full : #M = h
  weight : mass (activity a h) M = peak a h
  hole : free M x

theorem Opt.rise (opt : Opt a h x M) (hx : x ∈ block h) :
    Opt a (h+1) x (insert (rung h) M) := by
  have n := add_rung opt.feasible
  have full : #(insert (rung h) M) = h+1 := by
    rw [insert_size opt.feasible (rung_mem _),opt.full]
  refine ⟨n,full,?_,?_⟩
  · rw [next_mass _ n,full,prev_insert (rung_mem _),prev_id opt.feasible,opt.weight,peak]
  · intro e he xe
    rw [mem_insert] at he
    rcases he with rfl|he
    · obtain ⟨s,rfl⟩ := rung_tip_cases xe
      exact tip_fresh h s hx
    · exact opt.hole _ he xe

theorem Opt.slide (opt : Opt a h (tip h s) M) :
    Opt a (h+1) (tip (h+1) (!s)) (insert (rail h s) M) := by
  have n := add_rail opt.feasible opt.hole
  have full : #(insert (rail h s) M) = h+1 := by
    rw [insert_size opt.feasible (rail_mem _ _),opt.full]
  refine ⟨n,full,?_,?_⟩
  · rw [next_mass _ n,full,prev_insert (rail_mem _ _),prev_id opt.feasible,opt.weight,peak]
  · intro e he xe
    rw [mem_insert] at he
    rcases he with rfl|he
    · simp only [rail,mem_insert,mem_singleton] at xe
      rcases xe with eq|eq
      · exact tip_fresh h (!s) (eq.symm ▸ tip_mem h s)
      · exact tips_ne h s eq.symm
    · exact tip_free (mem_ensemble.mp opt.feasible).1 (!s) _ he xe

theorem expose (a : ℝ) (hx : x ∈ block h) : ∃ M, Opt a h x M := by
  induction h generalizing x with
  | zero =>
    exact ⟨∅,by constructor <;> simp [Matching,mass,peak,free]⟩
  | succ h ih =>
    rcases mem_next.mp hx with hx|⟨s,rfl⟩
    · obtain ⟨M,p⟩ := ih hx
      exact ⟨_,p.rise hx⟩
    · obtain ⟨M,p⟩ := ih (tip_mem h (!s))
      exact ⟨_,by simpa using p.slide⟩

end DimerLimit.Ladder
