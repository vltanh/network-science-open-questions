module

public import OrderedFlags.Fibers

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

private def sqDiff (u v : ℕ) := (u-v)^2 + (v-u)^2

private lemma sqDiff_eq (u v : ℕ) : sqDiff u v + 2 * v * u = u^2 + v^2 := by
  unfold sqDiff
  rcases le_total u v with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    have hh := Nat.sub_add_cancel h
    nlinarith
  rw [Nat.sub_eq_zero_of_le h]
  have hh := Nat.sub_add_cancel h
  nlinarith

private lemma tangent (u v : ℕ) : 21 * v^2 ≤ 25 * sqDiff u v + 30 * v * u := by
  nlinarith only [sqDiff_eq u v,sqDiff_eq (5*u) (2*v), Nat.zero_le (sqDiff (5*u) (2*v))]

private lemma spread (hq : Fintype.card F = q) (hD : finrank F V = D)
    (hd : 2 ≤ D) (w : V → ℕ) {B : ℕ} (hw : ∀ y, w y ≤ B) (hz : w 0 = 0) :
    (∑ a : Dual F V, sqDiff (q * hit w a) (∑ y, w y)) ≤ q * q ^ D * B * ∑ y, w y := by
  let L := ∑ y, w y
  have h₁ := first_moment hq hD hd w
  rw [hz,mul_zero,add_zero] at h₁
  have h₂ := second_moment hq hD hd w hw
  have h₃ := sum_congr (rfl : (univ : Finset (Dual F V)) = univ)
    (fun a _ => sqDiff_eq (q * hit w a) L)
  simp only [sum_add_distrib, mul_pow,← mul_sum,sum_const,smul_eq_mul,card_univ,
    card_dual hq hD] at h₃
  unfold L at h₃
  nlinarith only [h₂,h₃,congrArg (fun x => x * (∑ y, w y)) h₁]

private def freq {α β : Type} [DecidableEq β] (S : Finset α) (g : α → β) (b : β) :=
  #(S.filter fun i => g i = b)

private lemma freq_sum {α β : Type} [Fintype β] [DecidableEq β] (S : Finset α) (g : α → β) (k : β → ℕ) :
    ∑ b, freq S g b * k b = ∑ i ∈ S, k (g i) := by
  rw [← sum_fiberwise S g (fun i => k (g i))]
  apply sum_congr rfl
  intro b _
  exact (sum_const_nat fun i hi => congrArg k (mem_filter.mp hi).2).symm

variable {n r : ℕ} (f : Fin n → Flag F V) {S T : Finset (Fin n)}

omit [FiniteDimensional F V] [Fintype F] in
private lemma incidence_sum (S T : Finset (Fin n)) :
    ∑ i ∈ S, hit (freq T (col f)) (row f i) =
      ∑ j ∈ T, #(S.filter fun i => row f i (col f j) = 1) := by
  have h (i : Fin n) : hit (freq T (col f)) (row f i) =
      ∑ j ∈ T, if row f i (col f j) = 1 then (1 : ℕ) else 0 := by
    simpa only [hit,mul_ite,mul_one,mul_zero] using
      freq_sum T (col f) (fun b => if row f i b = 1 then 1 else 0)
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (card_filter _ _).symm

lemma rank_cut (hq : Fintype.card F = q) (hD : finrank F V = D) (hd : 2 ≤ D)
    (hf : Function.Injective f) (hc : Consistent f)
    (hs : ∀ i ∈ S, level f i = r) (ht : ∀ i ∈ T, level f i = r)
    (he : ∀ i ∈ S, ∀ j ∈ T, i < j) (hn : T.Nonempty) :
    21 * #S * #T + 30 * q * #T ≤ 25 * (q ^ D)^2 + 30 * q ^ D * #T := by
  let w := freq T (col f)
  let x := freq S (row f)
  have hw (b) : w b ≤ q ^ (D-r) :=
    col_size f hq hD hf hc (S := T.filter fun j => col f j = b)
      (fun j h => ht j (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hx (a) : x a ≤ q ^ (r-1) := by
    unfold x freq
    apply row_size f hq hf hc (a := a) _ (fun _ h => (mem_filter.mp h).2)
    exact fun i h => hs i (mem_filter.mp h).1
  have hz : w 0 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    have h : row f i (col f i) = 1 := (f i).property
    simp [(mem_filter.mp hi).2] at h
  have hw' : ∑ y, w y = #T := by
    simpa [w] using freq_sum T (col f) (fun _ => 1)
  let g (a : Dual F V) := sqDiff (q * hit w a) #T
  have hsp : (∑ a, g a) ≤ q * q^D * q^(D-r) * #T := by
    simpa only [g,hw'] using spread hq hD hd w hw hz
  obtain ⟨j,hj⟩ := hn
  have hr : 1 ≤ r := (level_pos f j).trans_eq (ht j hj)
  have hr' : r ≤ D := (ht j hj) ▸ height_le hD (through f j) (col f j)
  have hsq : (∑ i ∈ S, g (row f i)) ≤ (q ^ D)^2 * #T := by
    rw [← freq_sum S (row f) g]
    calc
      _ ≤ ∑ a, q^(r-1) * g a := sum_le_sum fun a _ => Nat.mul_le_mul_right _ (hx a)
      _ ≤ q ^ (r-1) * (q * q^D * q^(D-r) * #T) := by rw [← mul_sum]; gcongr
      _ = _ := by
        rw [show q ^ (r-1) * (q * q^D * q^(D-r) * #T) =
          (q^(r-1) * q * q^(D-r)) * q^D * #T by ring,← pow_succ,
          Nat.sub_add_cancel hr,← pow_add,Nat.add_sub_of_le hr',sq]
  have hi : q * (∑ i ∈ S, hit w (row f i)) + q * #T ≤ q^D * #T := by
    have hh := sum_le_sum (s := T) (fun j hj =>
      incoming_count f hq hD hf hc hs (ht j hj) (fun i h => he i h j hj))
    rw [← mul_sum, sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,
      mul_add,← incidence_sum f,mul_comm #T] at hh
    exact hh
  have hh := sum_le_sum (s := S) (fun i _ => tangent (q * hit w (row f i)) #T)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  unfold g at hsq
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr (show T.Nonempty from ⟨j,hj⟩))
  have ho := Nat.mul_le_mul_left (#T) hi
  linear_combination (norm := ring_nf) hh + 25*hsq + 30*ho
  exact le_rfl

end
end OrderedFlags
