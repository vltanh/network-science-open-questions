module

public import DimerLimit.GapLocal

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V} {T K : ℝ}

theorem transfer_split (g : Pairs G) (hm : M ∈ ensemble G) (hn : N ∈ ensemble G)
    (hu : free M u) (hz : free M z) (hv : free N v) (ne : u ≠ z) :
    let p := flipAt v (M,N)
    p.1 ∈ ensemble G ∧ p.2 ∈ ensemble G ∧ free p.1 v ∧
      ((free p.1 u ∧ free p.2 z) ∨ free p.1 z) := by
  obtain ⟨m,n,f,r⟩ := transfer g hm hn hu hz hv ne
  refine ⟨m,n,f,?_⟩
  let A := patch (M ∪ N) v
  have q := g.subset (mem_ensemble.mp hm).1
  have q' := g.subset (mem_ensemble.mp hn).1
  have cl : Closed (M ∪ N) A := (patch_spec (edges_union q q') v).2.1
  by_cases h : z ∈ A
  · left
    have out := (escape (mem_ensemble.mp hm).2 (mem_ensemble.mp hn).2 q q' hu hz hv ne).resolve_right
      (not_not.mpr h)
    constructor
    · intro e he x
      rcases mem_exchange.mp he with a|a
      · exact out (a.2 x)
      exact hu _ a.1 x
    · intro e he x
      rcases mem_exchange.mp he with a|a
      · exact hz _ a.1 x
      exact a.2 (cl _ (mem_union_right _ a.1) _ x h)
  · right
    intro e he x
    rcases mem_exchange.mp he with a|a
    · exact h (a.2 x)
    exact hz _ a.1 x

/-- A vacancy retained in the second matching supplies the factor at z. -/
theorem triangle_step (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (v : V) (ne : u ≠ z) :
    joint G b u z * vacancy G b v ≤
      joint G b u v * vacancy G b z + joint G b v z := by
  let A := event G (fun M => free M u ∧ free M v) ×ˢ event G (fun M => free M z)
  let B := event G (fun M => free M v ∧ free M z) ×ˢ ensemble G
  have pos (p) (hp : p ∈ A ∪ B) : 0 ≤ Gap.pair G b p := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨m,n⟩ := mem_product.mp h
      exact Gap.pair_nonneg hb (Gap.from_event m) (Gap.from_event n)
    obtain ⟨m,n⟩ := mem_product.mp h
    exact Gap.pair_nonneg hb (Gap.from_event m) n
  unfold joint vacancy
  rw [← Gap.rect,← Gap.rect,← Gap.left_mass hb,← sum_union_inter]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg (fun p hp =>
    pos p (mem_union_left _ (mem_inter.mp hp).1))))
  refine push_sum (flipAt v) ?_ (flip_inv v).injective.injOn ?_ pos
  · rintro ⟨M,N⟩ h
    obtain ⟨m,n⟩ := mem_product.mp h
    obtain ⟨a,c,f,l⟩ := transfer_split g (Gap.from_event m) (Gap.from_event n)
      (mem_event.mp m).2.1 (mem_event.mp m).2.2 (mem_event.mp n).2 ne
    rcases l with ⟨x,y⟩ | y
    · exact mem_union_left _ (mem_product.mpr ⟨mem_event.mpr ⟨mem_ensemble.mp a,x,f⟩,
        mem_event.mpr ⟨mem_ensemble.mp c,y⟩⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_event.mpr ⟨mem_ensemble.mp a,f,y⟩,c⟩)
  · intro p _
    simp only [Gap.pair,Gap.wt,div_mul_div_comm,flipAt,exchange_mass,le_refl]

theorem unit_edge (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (sub : M ⊆ G) (big : ∀ e ∈ M, K ≤ b e)
    (h : Next M u v) (ne : u ≠ v) : K * joint G b u v ≤ 1 := by
  rcases h with eq|⟨e,he,ae,de⟩
  · exact (ne eq).elim
  have eq : ({u,v} : Finset V) = e := by
    apply eq_of_subset_of_card_le (insert_subset ae (singleton_subset_iff.mpr de))
    rw [card_pair ne, g _ (sub he)]
  subst e
  refine (mul_le_mul_of_nonneg_right (big _ he) (show 0 ≤ joint G b u v from prob_nonneg hb _)).trans ?_
  rw [← marginal_eq (sub he)]
  exact prob_le_one hb _

theorem propagate (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hT : 1 ≤ T) (hK : 0 ≤ K) (mon : ∀ v, 1 ≤ T * vacancy G b v)
    (sub : M ⊆ G) (big : ∀ e ∈ M, K ≤ b e)
    {n : ℕ} (path : Reaches M n u z) (ne : u ≠ z) :
    K * joint G b u z ≤ n * T^2 * vacancy G b z := by
  have pt : 0 < T := zero_lt_one.trans_le hT
  have pos (v) : 0 < vacancy G b v := pos_of_mul_pos_right
    (zero_lt_one.trans_le (mon v)) pt.le
  induction n generalizing z with
  | zero =>
    obtain ⟨_,e,f,_⟩ := path
    exact (ne (e.symm.trans f)).elim
  | succ n ih =>
    obtain ⟨f,r,a,t⟩ := path
    let v := f n
    have path' : Reaches M n u v :=
      ⟨f,r,rfl,fun i hi => t i (hi.trans (Nat.lt_succ_self n))⟩
    have step : Next M v z := a ▸ t n (Nat.lt_succ_self n)
    by_cases y : v = z
    · rw [← y] at ne ⊢
      exact (ih path' ne).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (sq_nonneg _)) (pos v).le)
    have one := unit_edge g hb sub big step y
    by_cases x : u = v
    · rw [x]
      apply one.trans
      simp only [sq,mul_assoc]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n)
        (one_le_mul_of_one_le_of_one_le hT (mon z))
    apply le_of_mul_le_mul_right _ (pos v)
    have p := mul_le_mul_of_nonneg_left (triangle_step g hb v ne) hK
    have q := mul_le_mul_of_nonneg_right (ih path' x) (pos z).le
    have l := one_le_mul_of_one_le_of_one_le (mon v) (mon z)
    rw [Nat.cast_succ]
    linarith only [p,q,l,one]

end DimerLimit
