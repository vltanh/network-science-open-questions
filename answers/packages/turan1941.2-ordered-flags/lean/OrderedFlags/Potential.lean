module

public import OrderedFlags.Branches

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

variable {S : Set (Flag F V)} {m r j : ℕ}

def credit (S : Set (Flag F V)) (q D m : ℕ) :=
  ∏ i ∈ range D, (mass S D i) ^ (8 * q * m)

def branching (q D : ℕ) := 8 * 2 ^ D * (D + 1)^2 * q ^ D

omit [FiniteDimensional F V] [Fintype F] in
lemma credit_pos : 0 < credit S q D m :=
  prod_pos fun _ _ => Nat.pow_pos mass_pos

private lemma doubling {a b c : ℕ} (ha : 0 < a) (h : (a+1) * b ≤ a * c) :
    2 * b ^ a ≤ c ^ a := by
  have hbc : b ≤ c := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right b (Nat.le_succ a)).trans h) ha
  have hh (i : ℕ) : (a + i) * b ^ i ≤ a * c ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = ((a+1)*b + i*b) * b^i := by rw [pow_succ]; ring
        _ ≤ (a*c + i*c) * b^i :=
          Nat.mul_le_mul_right _ (Nat.add_le_add h (Nat.mul_le_mul_left _ hbc))
        _ = (a+i) * b^i * c := by ring
        _ ≤ a * c^i * c := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ,mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [← mul_assoc,mul_two]
  exact hh a

lemma credit_drop (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hm : q ≤ 2 ^ m) (hj : j ≤ D) {e : Flag F V} (he : e ∈ bucket S q D r j) :
    q ^ (j - r) * credit (insert e S) q D m ≤ credit S q D m := by
  have hp : 0 < q := hq ▸ Fintype.card_pos
  have hsub : Ico r j ⊆ range D := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hj)
  have hh : q ^ (j-r) = ∏ i ∈ range D, if i ∈ Ico r j then q else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub,prod_const,Nat.card_Ico]
  rw [hh,credit,credit,← prod_mul_distrib]
  apply prod_le_prod
  intro i _
  split
  · rename_i hi
    have hs := (mem_filter.mp he).2.2.2.2.2 i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    have h' := doubling (show 0 < 8 * q by positivity) (pass_drop hD hs)
    apply le_trans (Nat.mul_le_mul_right _ hm)
    rw [pow_mul _ (8*q) m,pow_mul _ (8*q) m,← mul_pow]
    exact Nat.pow_le_pow_left h' _
  · rw [one_mul]
    exact Nat.pow_le_pow_left mass_mono _

lemma branch_credit (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hd : 2 ≤ D) (hm : q ≤ 2 ^ m) (hj : j ≤ D) :
    (∑ e ∈ bucket S q D r j, credit (insert e S) q D m) ≤
      8 * 2 ^ D * q ^ D * credit S q D m := by
  have hp : 0 < q := hq ▸ Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := j - r) hp)
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ bucket S q D r j, credit S q D m :=
      sum_le_sum fun _ he => credit_drop hq hD hm hj he
    _ = #(bucket S q D r j) * credit S q D m := by simp
    _ ≤ (8 * 2 ^ D * q ^ D) * q ^ (j - r) * credit S q D m :=
      Nat.mul_le_mul_right _ (bucket_le hq hD hd hj)
    _ = _ := by ring

/-- A nonnegative sum can be charged to any covering family. -/
lemma cover_sum {α β : Type} [Fintype α] {E : Finset α} {I : Finset β}
    {B : β → Finset α} (h : ∀ e ∈ E, ∃ i ∈ I, e ∈ B i) (f : α → ℕ) :
    ∑ e ∈ E, f e ≤ ∑ i ∈ I, ∑ e ∈ B i, f e := by
  have hs (i : β) : ∑ e ∈ B i, f e = ∑ e, if e ∈ B i then f e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [hs]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := E) (fun _ => Nat.zero_le _))
  apply sum_le_sum
  intro e he
  obtain ⟨i,hi,hb⟩ := h e he
  exact le_trans (ite_eq_left hb).symm.le
    (single_le_sum (f := fun i => if e ∈ B i then f e else 0) (fun _ _ => Nat.zero_le _) hi)

lemma step_credit (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hd : 2 ≤ D) (hm : q ≤ 2 ^ m) :
    (∑ e ∈ univ.filter (Eligible S), credit (insert e S) q D m) ≤
      credit S q D m * branching q D := by
  let I := range (D+1) ×ˢ range (D+1)
  let B (p : ℕ × ℕ) := bucket S q D p.1 p.2
  have hc (e : Flag F V) (he : e ∈ univ.filter (Eligible S)) : ∃ p ∈ I, e ∈ B p := by
    obtain ⟨r,hr,j,hj,h⟩ := first_stop S q e (mem_filter.mp he).2 (height_le hD _ _)
    exact ⟨(r,j),mem_product.mpr ⟨hr,hj⟩,h⟩
  refine (cover_sum hc _).trans ?_
  calc
    _ ≤ ∑ _ ∈ I, 8 * 2 ^ D * q ^ D * credit S q D m := by
      apply sum_le_sum
      intro p hp
      exact branch_credit hq hD hd hm (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hp).2))
    _ = _ := by
      unfold I branching
      rw [sum_const,smul_eq_mul,card_product,card_range]
      ring

omit [FiniteDimensional F V] in
lemma initial_credit (hq : Fintype.card F = q) (hD : finrank F V = D) :
    credit S q D m ≤ (2 ^ D * q ^ D) ^ (8 * q * m * D) := by
  rw [credit,pow_mul _ (8*q*m)]
  calc
    _ ≤ ∏ _ ∈ range D, (2 ^ D * q ^ D) ^ (8*q*m) := by
      apply prod_le_prod
      intro i _
      apply Nat.pow_le_pow_left
      refine le_trans (sum_le_sum (s := univ) (fun y _ =>
        weight_le (S := S) (D := D) (j := i) (y := y))) ?_
      rw [sum_const,smul_eq_mul,card_univ,card_vector hq hD,mul_comm]
    _ = _ := by rw [prod_const,card_range]

end
end OrderedFlags
