module

public import MatchingRatio.Counts

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

noncomputable def cluster (G : Edges V) (u : V) : Finset V := by
  classical
  exact univ.filter fun x => ∀ S : Finset V, Closed G S → u ∈ S → x ∈ S

theorem mem_cluster : x ∈ cluster G u ↔ ∀ S : Finset V, Closed G S → u ∈ S → x ∈ S := by
  simp [cluster]

theorem cluster_center (G : Edges V) (u : V) : u ∈ cluster G u :=
  mem_cluster.mpr (fun _ _ a => a)

theorem cluster_closed (G : Edges V) (u : V) : Closed G (cluster G u) := by
  intro e he x hx xc y hy
  exact mem_cluster.mpr (fun S cl a => cl e he x hx (mem_cluster.mp xc S cl a) hy)

theorem cluster_sub (cl : Closed G S) (hu : u ∈ S) : cluster G u ⊆ S :=
  fun _ hx => mem_cluster.mp hx _ cl hu

theorem cluster_size (h : Pairs G) (v : V) :
    #(cluster G v) ≤ #(inside G (cluster G v)) + 1 := by
  let A := cluster G v
  let F := A.powerset.filter fun S => v ∈ S ∧ #S ≤ #(inside G S) + 1
  have ok (D : Finset V) : D ∈ F ↔ D ⊆ A ∧ v ∈ D ∧ #D ≤ #(inside G D) + 1 := by
    simp only [F, mem_filter, mem_powerset]
  have init : {v} ∈ F := (ok _).mpr (by simp [A,cluster_center])
  obtain ⟨S,hs,maximal⟩ := exists_max_image F card ⟨_,init⟩
  obtain ⟨sub,hv,hc⟩ := (ok S).mp hs
  suffices cl : Closed G S by
    have eq : cluster G v = S := Subset.antisymm (cluster_sub cl hv) sub
    rw [eq]
    exact hc
  intro e he x hx hxs
  by_contra no
  have inter : 1 ≤ #(S ∩ e) := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxs,hx⟩⟩
  have grow : #(S ∪ e) ≤ #S + 1 := by
    have sum := card_union_add_card_inter S e
    rw [h e he] at sum
    omega
  have edges : inside G S ⊂ inside G (S ∪ e) := by
    constructor
    · intro f hf
      exact mem_inside.mpr ⟨(mem_inside.mp hf).1,(mem_inside.mp hf).2.trans subset_union_left⟩
    · intro le
      exact no (mem_inside.mp (le (mem_inside.mpr ⟨he,subset_union_right⟩))).2
  have sub' : e ⊆ A := by
    exact cluster_closed G v e he x hx (sub hxs)
  have hi := card_lt_card edges
  have yes := maximal (S ∪ e) ((ok _).mpr
    ⟨union_subset sub sub',mem_union_left _ hv,by omega⟩)
  exact no (subset_union_right.trans (eq_of_subset_of_card_le subset_union_left yes).symm.subset)

omit [DecidableEq V] in
theorem full_closed (G : Edges V) : Closed G univ :=
  fun _ _ _ _ _ => subset_univ _

omit [Fintype V] [DecidableEq V] in
theorem Closed.mono (cl : Closed G S) (t : M ⊆ G) : Closed M S :=
  fun e he => cl e (t he)

omit [Fintype V] in
theorem Closed.count (cl : Closed G S) (g : Pairs G) (m : M ∈ states G A) :
    2 * #(inside M S) + #(A ∩ S) = #S := by
  have e : covered (inside M S) = S \ A := by
    ext x
    rw [mem_sdiff,← state_free m,← not_iff_not,← free_iff]
    constructor
    · intro f p
      exact p.2 (fun e he a => f e (mem_inside.mpr ⟨he,cl _ (state_sub m he) x a p.1⟩) a)
    · intro f e he a
      exact f ⟨(mem_inside.mp he).2 a,fun b => b e (inside_subset he) a⟩
  rw [← twice_inside (state_mat m) (g.subset (state_sub m)),e,inter_comm,
    card_sdiff_add_card_inter]

theorem state_count (g : Pairs G) (m : M ∈ states G A) :
    2 * #M + #A = Fintype.card V := by
  simpa [inside] using (full_closed G).count g m

theorem Model.even (h : Model G b K) : ∃ n : ℕ, Fintype.card V = 2*n := by
  obtain ⟨M,m⟩ : (states G ∅).Nonempty := by
    by_contra! no
    have p := h.perfect
    simp [Z,no] at p
  exact ⟨#M,by simpa using (state_count h.graph m).symm⟩

theorem Model.diag (h : Model G b K) (u : V) : C G b u u = 0 := by
  have eq : states G ({u,u} : Finset V) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro M m
    have k := state_count h.graph m
    obtain ⟨n,ne⟩ := h.even
    simp only [insert_eq_of_mem (mem_singleton_self u),card_singleton] at k
    omega
  simp only [C,ratio,eq,sum_empty]

omit [Fintype V] [DecidableEq V] in
theorem state_self (m : M ∈ states G A) : M ∈ states M A :=
  mem_states.mpr ⟨mem_ensemble.mpr ⟨Subset.rfl,state_mat m⟩,(mem_states.mp m).2⟩

theorem cluster_count (g : Pairs G) (m : M ∈ states G A) (n : N ∈ states G B) (v : V) :
    let S := cluster (M ∪ N) v
    #(A ∩ S) + #(B ∩ S) = 0 ∨ #(A ∩ S) + #(B ∩ S) = 2 := by
  let S := cluster (M ∪ N) v
  have c := cluster_closed (M ∪ N) v
  have a := (c.mono subset_union_left).count (g.subset (state_sub m)) (state_self m)
  have d := (c.mono subset_union_right).count (g.subset (state_sub n)) (state_self n)
  have q := cluster_size (edges_union (g.subset (state_sub m)) (g.subset (state_sub n))) v
  have w : inside (M ∪ N) S = inside M S ∪ inside N S := filter_union _ _ _
  rw [w] at q
  have j := card_union_le (inside M S) (inside N S)
  dsimp only [S] at *
  omega

end MatchingRatio
