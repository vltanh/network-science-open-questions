module

public import MatchingRatio.Cluster

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

/-- A union of connected components separating P from the other marked vertices. -/
def Pick (G : Edges V) (D P : Finset V) := ∃ S, Closed G S ∧ D ∩ S = P

noncomputable def marked (G : Edges V) (D P : Finset V) : Finset V := by
  classical
  exact if h : Pick G D P then h.choose else ∅

noncomputable def twist (D P : Finset V) (p : Edges V × Edges V) :=
  let W := marked (p.1 ∪ p.2) D P
  (exchange W p.1 p.2,exchange W p.2 p.1)

theorem twist_inv (D P : Finset V) : Function.Involutive (twist D P) := by
  intro p
  simp only [twist,exchange_union,exchange_twice]

def toggle (A P : Finset V) := (A \ P) ∪ (P \ A)

theorem swap_state (cl : Closed (M ∪ N) S) (m : M ∈ states G A) (n : N ∈ states G B)
    (dis : Disjoint (A ∩ B) S) : exchange S M N ∈ states G (toggle A ((A ∪ B) ∩ S)) := by
  refine mem_states.mpr ⟨exchange_mem cl (state_ens m) (state_ens n),?_⟩
  intro x
  have k : x ∈ A → x ∈ B → x ∉ S := fun a b => disjoint_left.mp dis (mem_inter.mpr ⟨a,b⟩)
  simp only [exchange_free cl,state_free m,state_free n,toggle,mem_union,mem_sdiff,mem_inter]
  tauto

theorem twist_state {p : Edges V × Edges V} (m : p ∈ both G A B) (dis : Disjoint (A ∩ B) D)
    (hit : Pick (p.1 ∪ p.2) (A ∪ B) D) :
    twist (A ∪ B) D p ∈ both G (toggle A D) (toggle B D) := by
  let S := marked (p.1 ∪ p.2) (A ∪ B) D
  have h : Closed (p.1 ∪ p.2) S ∧ (A ∪ B) ∩ S = D := by
    unfold S marked
    rw [dite_eq_left hit]
    exact hit.choose_spec
  have cl : Closed (p.2 ∪ p.1) S := by rw [union_comm]; exact h.1
  obtain ⟨i,j⟩ := mem_product.mp m
  have k : Disjoint (A ∩ B) S := by
    refine disjoint_left.mpr fun x hx xs => disjoint_left.mp dis hx ?_
    rw [← h.2]
    exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hx).1,xs⟩
  have a := swap_state h.1 i j k
  have c := swap_state cl j i (by rwa [inter_comm])
  rw [h.2] at a
  rw [union_comm B,h.2] at c
  exact mem_product.mpr ⟨a,c⟩

open scoped Classical in
theorem Model.pick_bound (h : Model G b K) (D : Finset V) (dis : Disjoint (A ∩ B) D) :
    (∑ p ∈ both G A B with Pick (p.1 ∪ p.2) (A ∪ B) D, pair G b p) ≤
    ratio G b (toggle A D) * ratio G b (toggle B D) := by
  rw [← rect]
  apply push_sum (twist (A ∪ B) D)
  · intro p hp
    exact twist_state (mem_filter.mp hp).1 dis (mem_filter.mp hp).2
  · exact (twist_inv _ _).injective.injOn
  · exact fun _ _ => (turn_mass _ _ _ _ _).ge
  exact fun _ m => h.pair_nn m

open scoped Classical in
theorem Model.pick_cost (h : Model G b K) (dis : Disjoint A B) (D : Finset V) :
    (∑ p ∈ both G A B with Pick (p.1 ∪ p.2) (A ∪ B) D, pair G b p) ≤
    ratio G b (toggle A D) * ratio G b (toggle B D) :=
  h.pick_bound D (by simp [disjoint_iff_inter_eq_empty.mp dis])

variable [Fintype V]

theorem mate (g : Pairs G) (m : M ∈ states G A) (n : N ∈ states G B)
    (nx : x ∉ A ∩ B) (hx : x ∈ A ∪ B) :
    ∃ y ∈ (A ∪ B).erase x, y ∉ A ∩ B ∧ Pick (M ∪ N) (A ∪ B) {x,y} := by
  let S := cluster (M ∪ N) x
  have xhit := mem_inter.mpr ⟨hx,cluster_center (M ∪ N) x⟩
  have d : Disjoint (A ∩ S) (B ∩ S) := by
    refine disjoint_left.mpr ?_
    intro t ta tb
    obtain ⟨at',ts⟩ := mem_inter.mp ta
    have bt := (mem_inter.mp tb).1
    have ne : x ≠ t := fun e => nx (e.symm ▸ mem_inter.mpr ⟨at',bt⟩)
    have count (H : Finset V) (p : x ∈ H) (q : t ∈ H ∩ S) : 2 ≤ #(H ∩ S) := by
      rw [← card_pair ne]
      exact card_le_card (insert_subset (mem_inter.mpr ⟨p,cluster_center _ _⟩)
        (singleton_subset_iff.mpr q))
    have one (H : Finset V) (q : t ∈ H ∩ S) : 1 ≤ #(H ∩ S) := card_pos.mpr ⟨_,q⟩
    have cc := cluster_count g m n x
    change #(A ∩ S) + #(B ∩ S) = 0 ∨ #(A ∩ S) + #(B ∩ S) = 2 at cc
    rcases mem_union.mp hx with a|b
    · have := count A a ta
      have := one B tb
      omega
    have := count B b tb
    have := one A ta
    omega
  have out (t : V) (ht : t ∈ S) : t ∉ A ∩ B := fun a => disjoint_left.mp d
    (mem_inter.mpr ⟨(mem_inter.mp a).1,ht⟩) (mem_inter.mpr ⟨(mem_inter.mp a).2,ht⟩)
  have eq : #((A ∪ B) ∩ S) = 2 := by
    have r : 0 < #((A ∪ B) ∩ S) := card_pos.mpr ⟨_,xhit⟩
    rw [union_inter_distrib_right,card_union_of_disjoint d] at r ⊢
    exact (cluster_count g m n x).resolve_left (Nat.ne_of_gt r)
  obtain ⟨u,v,ne,uv⟩ := card_eq_two.mp eq
  have st : ({u,v} : Finset V) ⊆ S := uv ▸ inter_subset_right
  change x ∈ (A ∪ B) ∩ S at xhit
  rw [uv,mem_insert,mem_singleton] at xhit
  rcases xhit with rfl|rfl
  · have sub : (A ∪ B) ∩ S ⊆ (A ∪ B) := inter_subset_left
    rw [uv] at sub
    exact ⟨v,mem_erase.mpr ⟨ne.symm,sub (by simp)⟩,out _ (st (by simp)),S,cluster_closed _ _,uv⟩
  have sub : (A ∪ B) ∩ S ⊆ (A ∪ B) := inter_subset_left
  rw [uv] at sub
  exact ⟨u,mem_erase.mpr ⟨ne,sub (by simp)⟩,out _ (st (by simp)),S,cluster_closed _ _,uv.trans (pair_comm _ _)⟩

theorem Model.exchange_bound (h : Model G b K) (nx : x ∉ A ∩ B) (hx : x ∈ A ∪ B) :
    ratio G b A * ratio G b B ≤
      ∑ y ∈ ((A ∪ B).erase x \ (A ∩ B)), ratio G b (toggle A {x,y}) * ratio G b (toggle B {x,y}) := by
  classical
  rw [← rect]
  refine (finite_budget (Q := fun y p => Pick (p.1 ∪ p.2) (A ∪ B) {x,y})
    (I := ((A ∪ B).erase x \ (A ∩ B))) (fun _ m => h.pair_nn m) ?_).trans ?_
  · intro p hp
    obtain ⟨y,hy,ny,hit⟩ := mate h.graph (mem_product.mp hp).1 (mem_product.mp hp).2 nx hx
    exact ⟨y,mem_sdiff.mpr ⟨hy,ny⟩,hit⟩
  refine sum_le_sum fun y hy => h.pick_bound {x,y} ?_
  have ny := (mem_sdiff.mp hy).2
  simp [disjoint_insert_right,nx,ny]

theorem Model.pairing (h : Model G b K) (dis : Disjoint A B) (hx : x ∈ A ∪ B) :
    ratio G b A * ratio G b B ≤
      ∑ y ∈ (A ∪ B).erase x, ratio G b (toggle A {x,y}) * ratio G b (toggle B {x,y}) := by
  have a := h.exchange_bound (x := x) (by simp [disjoint_iff_inter_eq_empty.mp dis]) hx
  simpa [disjoint_iff_inter_eq_empty.mp dis] using a

end MatchingRatio
