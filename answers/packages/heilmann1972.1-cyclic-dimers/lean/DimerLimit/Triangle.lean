module

public import DimerLimit.Swap

public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

omit [DecidableEq V] in
theorem prob_or (hb : ∀ e ∈ G, 0 ≤ b e) (P Q : Edges V → Prop) :
    prob G b (fun M => P M ∨ Q M) ≤ prob G b P + prob G b Q := by
  classical
  have eq : event G (fun M => P M ∨ Q M) = event G P ∪ event G Q := by
    ext M
    simp only [mem_union, mem_event]
    tauto
  unfold prob
  rw [eq,← add_div]
  refine div_le_div_of_nonneg_right ?_ (part_pos hb).le
  rw [← sum_union_inter]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun M h => mass_nonneg hb (mem_event.mp (mem_inter.mp h).1).1.1

theorem prob_transfer (hb : ∀ e ∈ G, 0 ≤ b e)
    {P Q R : Edges V → Prop} (i : Edges V × Edges V → Edges V × Edges V)
    (inv : Function.Involutive i)
    (step : ∀ p, mass b p.1 * mass b p.2 ≤ mass b (i p).1 * mass b (i p).2)
    (hit : ∀ M ∈ ensemble G, ∀ N ∈ ensemble G, P M → Q N →
      (i (M,N)).1 ∈ ensemble G ∧ (i (M,N)).2 ∈ ensemble G ∧ R (i (M,N)).1) :
    prob G b P * prob G b Q ≤ prob G b R := by
  let W (p : Edges V × Edges V) := mass b p.1 * mass b p.2
  have le : ∑ p ∈ event G P ×ˢ event G Q, W p ≤
      ∑ p ∈ event G R ×ˢ ensemble G, W p := by
    refine push_sum i ?_ inv.injective.injOn (fun x _ => step x) ?_
    · rintro ⟨M,N⟩ hp
      obtain ⟨a,c⟩ := mem_product.mp hp
      obtain ⟨m,m'⟩ := mem_event.mp a
      obtain ⟨n,n'⟩ := mem_event.mp c
      obtain ⟨h,k,r⟩ := hit M (mem_ensemble.mpr m) N (mem_ensemble.mpr n) m' n'
      exact mem_product.mpr ⟨mem_event.mpr ⟨mem_ensemble.mp h,r⟩,k⟩
    · intro p hp
      obtain ⟨a,c⟩ := mem_product.mp hp
      exact mul_nonneg (mass_nonneg hb (mem_event.mp a).1.1)
        (mass_nonneg hb (mem_ensemble.mp c).1)
  rw [sum_product,sum_product] at le
  simp only [W, ← mul_sum, ← sum_mul] at le
  have hp := part_pos hb
  unfold prob
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) hp]
  exact (mul_le_mul_of_nonneg_right le hp.le).trans_eq (by unfold part; ring)

/-- A weighted two-sample inequality for missing pairs of vertices.
The pivot may be in either colour class or in a graph with odd cycles. -/
theorem joint_triangle (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (v : V) (ne : u ≠ z) :
    joint G b u z * vacancy G b v ≤ joint G b u v + joint G b v z := by
  apply le_trans _ (prob_or hb (fun M => free M u ∧ free M v)
    (fun M => free M v ∧ free M z))
  apply prob_transfer hb (flipAt v) (flip_inv v)
  · intro p
    exact le_of_eq (exchange_mass _ _ _ _).symm
  intro M hm N hn h hv
  obtain ⟨a,c,f,e⟩ := transfer g hm hn h.1 h.2 hv ne
  exact ⟨a,c,e.imp (fun y => ⟨y,f⟩) (fun y => ⟨f,y⟩)⟩

end DimerLimit
