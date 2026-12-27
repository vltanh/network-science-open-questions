module

public import DimerLimit.GapMoment

@[expose] public section

open Finset

namespace DimerLimit.Gap

variable {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ}
    {S : Finset V} {z : V → ℝ}

noncomputable def value (G : Edges V) (b : Finset V → ℝ) (z : V → ℝ) (A : Finset V) :=
  prob G b (Clears A) * ∏ i ∈ A, z i

noncomputable def coeff (G : Edges V) (b : Finset V → ℝ) (z : V → ℝ)
    (S : Finset V) (j : ℕ) := ∑ A ∈ S.powersetCard j, value G b z A

omit [DecidableEq V] in
theorem value_pos (hb : ∀ e ∈ G, 0 ≤ b e) (hz : ∀ i ∈ S, 0 ≤ z i)
    {A : Finset V} (sub : A ⊆ S) : 0 ≤ value G b z A :=
  mul_nonneg (prob_nonneg hb _) (prod_nonneg fun i hi => hz i (sub hi))

theorem coeff_step (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (hz : ∀ i ∈ S, 0 ≤ z i)
    (j : ℕ) : coeff G b z S (j+2) ≤ coeff G b z S j * coeff G b z S 2 := by
  let I := (S.powersetCard (j+2)).sigma fun A => A.powersetCard 2
  let f := value G b z
  let E := fun p : (_ : Finset V) × Finset V => (p.1 \ p.2,p.2)
  have step (A : Finset V) (ha : A ∈ S.powersetCard (j+2)) :
      f A ≤ ∑ B ∈ A.powersetCard 2, f (A \ B) * f B := by
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
    apply le_trans (mul_le_mul_of_nonneg_right (free_sum g hb (A := A) (by omega))
      (prod_nonneg (f := z) fun i hi => hz i (sa hi)))
    rw [sum_mul]
    apply le_of_eq
    apply sum_congr rfl
    intro B hB
    unfold f value
    rw [← prod_sdiff (f := z) (mem_powersetCard.mp hB).1]
    ring
  unfold coeff
  apply le_trans (sum_le_sum step)
  rw [sum_sigma']
  have eq : ∑ p ∈ S.powersetCard j ×ˢ S.powersetCard 2, f p.1 * f p.2 =
      (∑ A ∈ S.powersetCard j, f A) * ∑ B ∈ S.powersetCard 2, f B := by
    simp only [sum_product,← mul_sum,← sum_mul]
  refine le_trans ?_ eq.le
  apply push_sum E
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_sigma.mp hp
    obtain ⟨u,v⟩ := mem_powersetCard.mp h1
    obtain ⟨w,x⟩ := mem_powersetCard.mp h2
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans u,?_⟩,
      mem_powersetCard.mpr ⟨w.trans u,x⟩⟩
    simp [E,card_sdiff_of_subset w,v,x]
  · intro p hp q hq same
    have recov (p) (hp : p ∈ I) : Sigma.mk ((E p).1 ∪ (E p).2) (E p).2 = p := by
      simp only [E,sdiff_union_of_subset (mem_powersetCard.mp (mem_sigma.mp hp).2).1]
    rw [← recov p hp,← recov q hq,same]
  · exact fun _ _ => le_rfl
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mul_nonneg (value_pos hb hz (mem_powersetCard.mp a).1)
      (value_pos hb hz (mem_powersetCard.mp b).1)

theorem even_coeff {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ}
    {S : Finset V} {z : V → ℝ} (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e)
    (hz : ∀ i ∈ S, 0 ≤ z i) (k : ℕ) :
    (∑ A ∈ S.powersetCard (2*k),
      prob G b (fun M => ∀ i ∈ A, free M i) * ∏ i ∈ A, z i) ≤
    (∑ A ∈ S.powersetCard 2,
      prob G b (fun M => ∀ i ∈ A, free M i) * ∏ i ∈ A, z i)^k := by
  change coeff G b z S (2*k) ≤ coeff G b z S 2 ^ k
  induction k with
  | zero =>
    simp only [mul_zero,pow_zero,coeff,powersetCard_zero,sum_singleton,value,prod_empty,mul_one]
    exact prob_le_one hb _
  | succ k ih =>
    rw [mul_add,mul_one,pow_succ]
    refine (coeff_step g hb hz _).trans (mul_le_mul_of_nonneg_right ih ?_)
    exact sum_nonneg fun A ha => value_pos hb hz (mem_powersetCard.mp ha).1

end DimerLimit.Gap
