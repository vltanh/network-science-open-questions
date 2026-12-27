module

public import DimerLimit.Scan

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S T e : Finset V}
    {i k j : ℕ} {b : Finset V → ℝ}

def Ahead (M N : Edges V) (i : ℕ) : Prop :=
  let S := scan (M ∪ N) i
  #(inside M S) < #(inside N S)

noncomputable def firstHit (M N : Edges V) : ℕ := by
  classical
  exact if h : ∃ i, Ahead M N i then Nat.find h else 0

noncomputable def firstBlock (M N : Edges V) := scan (M ∪ N) (firstHit M N)

theorem hit_iff (h : ∃ i, Ahead M N i) :
    firstHit M N = i ↔ Ahead M N i ∧ ∀ n < i, ¬Ahead M N n := by
  classical
  rw [firstHit,dite_eq_left h,Nat.find_eq_iff]

theorem hit_exists (gm : Pairs M) (gn : Pairs N) (lt : #M < #N) :
    ∃ i, Ahead M N i := by
  obtain ⟨j,hj⟩ := scan_full (edges_union gm gn)
  have eq {R : Edges V} (sub : R ⊆ M ∪ N) : inside R (scan (M ∪ N) j) = R := by
    refine Subset.antisymm inside_subset fun e he => mem_inside.mpr ⟨he,?_⟩
    have t := sub he
    rw [← hj] at t
    exact (mem_inside.mp t).2
  refine ⟨j,?_⟩
  simp only [Ahead,eq (R := M) subset_union_left,eq (R := N) subset_union_right,lt]

theorem prefix_gap (gm : Pairs M) (gn : Pairs N) (n : Matching N) (lt : #M < #N) :
    #(inside N (firstBlock M N)) = #(inside M (firstBlock M N)) + 1 := by
  have p := hit_exists gm gn lt
  have yes := (hit_iff p).mp (rfl : firstHit M N = firstHit M N)
  unfold firstBlock
  cases z : firstHit M N with
  | zero =>
    rw [z] at yes
    have c := yes.1
    change #(inside M ∅) < #(inside N ∅) at c
    rw [inside_zero gm,inside_zero gn] at c
    exact (lt_irrefl _ c).elim
  | succ i =>
    rw [z] at yes
    have l := yes.1
    have e := yes.2 i (Nat.lt_succ_self _)
    simp only [Ahead] at l e
    have s := scan_unit n gm gn i
    omega

theorem inside_exchange (sub : T ⊆ S) (M N : Edges V) :
    inside (exchange S M N) T = inside N T := by
  ext e
  simp only [mem_inside,mem_exchange]
  constructor
  · rintro ⟨c,d⟩
    exact ⟨(c.resolve_right (fun f => f.2 (d.trans sub))).1,d⟩
  · rintro ⟨c,d⟩
    exact ⟨.inl ⟨c,d.trans sub⟩,d⟩

theorem exchange_card (S : Finset V) (M N : Edges V) :
    #(exchange S M N) + #(inside M S) = #M + #(inside N S) := by
  unfold exchange
  rw [card_union_of_disjoint]
  · have h : #(inside M S) + #(M.filter (fun e => ¬ e ⊆ S)) = #M :=
      card_filter_add_card_filter_not (fun e => e ⊆ S)
    omega
  exact disjoint_left.mpr fun e he h => (mem_filter.mp h).2 (mem_inside.mp he).2

theorem firstBlock_recover (gm : Pairs M) (gn : Pairs N) (lt : #M < #N) :
    let S := firstBlock M N
    firstBlock (exchange S N M) (exchange S M N) = S := by
  intro S
  have p := hit_exists gm gn lt
  have yes := (hit_iff p).mp (rfl : firstHit M N = firstHit M N)
  have eq (i) (hi : i ≤ firstHit M N) :
      Ahead (exchange S N M) (exchange S M N) i ↔ Ahead M N i := by
    have f : scan (M ∪ N) i ⊆ S := scan_mono (edges_union gm gn) hi
    simp only [Ahead,exchange_union,union_comm N M,inside_exchange f]
  have good := (eq _ le_rfl).mpr yes.1
  have hit := (hit_iff ⟨_,good⟩).mpr ⟨good,fun n hn z => yes.2 n hn ((eq n hn.le).mp z)⟩
  rw [firstBlock,exchange_union,union_comm N M,hit]
  rfl

noncomputable def reflect (p : Edges V × Edges V) : Edges V × Edges V :=
  let S := firstBlock p.1 p.2
  (exchange S p.1 p.2, exchange S p.2 p.1)

noncomputable def undo (p : Edges V × Edges V) : Edges V × Edges V :=
  let S := firstBlock p.2 p.1
  (exchange S p.1 p.2, exchange S p.2 p.1)

theorem reflect_inj (gm : Pairs M) (gn : Pairs N) (lt : #M < #N) :
    undo (reflect (M,N)) = (M,N) := by
  have f := firstBlock_recover gm gn lt
  simp only [undo,reflect,f,exchange_twice]

theorem reflect_into (g : Pairs G) (lt : i ≤ j) (m : M ∈ sized G i)
    (n : N ∈ sized G (j+1)) :
    reflect (M,N) ∈ sized G (i+1) ×ˢ sized G j ∧ undo (reflect (M,N)) = (M,N) := by
  obtain ⟨hm,sm⟩ := mem_filter.mp m
  obtain ⟨hn,sn⟩ := mem_filter.mp n
  have gm := g.subset (mem_ensemble.mp hm).1
  have gn := g.subset (mem_ensemble.mp hn).1
  have p : #M < #N := by omega
  let S := firstBlock M N
  have cl : Closed (M ∪ N) S := scan_closed (edges_union gm gn) _
  have cl' : Closed (N ∪ M) S := by rw [union_comm]; exact cl
  have y := prefix_gap gm gn (mem_ensemble.mp hn).2 p
  change #(inside N S) = #(inside M S)+1 at y
  refine ⟨mem_product.mpr ⟨mem_filter.mpr ⟨exchange_mem cl hm hn,?_⟩,
    mem_filter.mpr ⟨exchange_mem cl' hn hm,?_⟩⟩,reflect_inj gm gn p⟩
  · change #(exchange S M N) = i+1
    have z := exchange_card S M N
    omega
  · change #(exchange S N M) = j
    have z := exchange_card S N M
    omega

omit [DecidableEq V] in
theorem total_prod (F H : Finset (Edges V)) (b : Finset V → ℝ) :
    total F b * total H b =
      ∑ p ∈ F ×ˢ H, mass (activity b) p.1 * mass (activity b) p.2 := by
  rw [total,total,sum_mul_sum,sum_product]

/-- Weighted matchings have decreasing adjacent coefficient ratios. -/
theorem log_concavity (g : Pairs G) (b : Finset V → ℝ) (lt : i ≤ j) :
    total (sized G i) b * total (sized G (j+1)) b ≤
      total (sized G (i+1)) b * total (sized G j) b := by
  rw [total_prod,total_prod]
  have ok (p : Edges V × Edges V) (hp : p ∈ sized G i ×ˢ sized G (j+1)) :=
    reflect_into g lt (mem_product.mp hp).1 (mem_product.mp hp).2
  apply push_sum reflect (fun p hp => (ok p hp).1)
  · intro p hp q hq eq
    exact (ok p hp).2.symm.trans ((congrArg undo eq).trans (ok q hq).2)
  · intro p _
    exact (exchange_mass _ _ _ _).ge
  intro p _
  rw [mass_exp,mass_exp]
  positivity

end DimerLimit
