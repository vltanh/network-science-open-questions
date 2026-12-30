module

public import SparseColours.BoundedExponential
public import SparseColours.RelativeMass
public import SparseColours.EarlyDefs

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Early

open SparseColours.Occ
open Real (exp sqrt)

variable {n m q r j Γ R : ℕ} [NeZero q]

private def bag (w : Fin m → Pair (Fin n)) : Graph (Fin n) := ↑(List.ofFn w)

private def value (q : ℕ) [NeZero q] (w : Fin m → Pair (Fin n)) : ℝ :=
  opt q (bag w)

private lemma value_step (q : ℕ) [NeZero q] (u v : Fin m → Pair (Fin n)) (i : Fin m)
    (h : ∀ k, k ≠ i → u k = v k) : value q u ≤ value q v + 1 := by
  obtain ⟨c,hc⟩ := exists_opt q (bag v)
  unfold value
  rw [← hc]
  suffices cost q (bag u) c ≤ cost q (bag v) c + 1 by
    exact_mod_cast (opt_le q (bag u) c).trans this
  let g := fun a : Pair (Fin n) => if c a.val.1 = c a.val.2 then 1 else (0:ℕ)
  change ((List.ofFn u).map g).sum ≤ ((List.ofFn v).map g).sum + 1
  rw [List.map_ofFn,List.map_ofFn,List.sum_ofFn,List.sum_ofFn,
    ← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (g ∘ v) (mem_univ i)]
  have he : ∑ k ∈ univ.erase i, (g ∘ u) k = ∑ k ∈ univ.erase i, (g ∘ v) k :=
    sum_congr rfl fun k hk => congrArg g (h k (mem_erase.mp hk).1)
  rw [he]
  have hi : (g ∘ u) i ≤ 1 := by simp [g]; split <;> omega
  omega

private lemma value_changes (q : ℕ) [NeZero q] :
    Shift.smallChanges (value (m:=m) (n:=n) q) := by
  intro u v i h
  have h₁ := value_step q u v i h
  have h₂ := value_step q v u i (fun k hk => (h k hk).symm)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

private lemma fresh_exp (hn : 2 ≤ n) (hΓ : m ≤ Γ*n) (hm : m ≤ n.choose 2)
    {f : (Fin m → Pair (Fin n)) → ℝ} (hf : Shift.smallChanges f)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/6) :
    avg (fun w : Fresh (Fin n) m => exp (t * (avg f - f w.val))) ≤
      penalty Γ * exp (18*m*t^2) := by
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa
  have := pair_nonempty hn'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Shift.lower_exp hf ht ht')
    (show 0 ≤ penalty Γ from (Real.exp_pos _).le))
  refine le_trans ?_ (fresh_avg (Γ:=Γ) (L:=m) hn' (by simpa) (by simpa [lengthAll])
    (f:=fun w => exp (t*(avg f-f w))) fun _ => (Real.exp_pos _).le)
  apply le_of_eq; congr!

/-- A cost gap between a successful prefix and a failing one has a Gaussian penalty.
The same centring cancels in the product of the exponential bounds. -/
private lemma separated (hn : 2 ≤ n) (hΓ : m ≤ Γ*n) (hm : m ≤ n.choose 2)
    (q : ℕ) [NeZero q] (r j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/6) :
    failureProb (Fin n) q r m * (1 - failureProb (Fin n) q j m) * exp (t*(r-(j:ℝ))) ≤
      (penalty Γ)^2 * exp (36*m*t^2) := by
  let f := value (n:=n) (m:=m) q
  let p := failureProb (Fin n) q r m
  let u := 1 - failureProb (Fin n) q j m
  let X (a : ℕ) (w : Fresh (Fin n) m) := feasible q a (edgeBag w)
  have : Nonempty (Fresh (Fin n) m) := by
    apply Fintype.card_pos_iff.mp
    refine lt_of_lt_of_eq (fresh_pos (V:=Fin n) (L:=m) (by simpa [lengthAll])) ?_
    congr!
  have hp : p = avg (fun w => 1 - X r w) := by
    rw [avg_sub,avg_const]
    unfold X
    rw [(success_moments q r hm).1,sub_sub_cancel]
  have hu : u = avg (X j) := (success_moments q j hm).1.symm
  have hc : Shift.smallChanges f := value_changes _
  have hc' : Shift.smallChanges (fun w => -f w) := by
    intro a b i h
    rw [neg_sub_neg]
    exact hc b a i (fun k hk => (h k hk).symm)
  have ht₁ : u * exp (t * (avg f - j)) ≤ penalty Γ * exp (18*m*t^2) := by
    rw [hu, ← avg_mul]
    refine le_trans (avg_le ?_) (fresh_exp hn hΓ hm hc ht ht')
    intro w
    unfold X feasible
    split
    · next h =>
        rw [one_mul,Real.exp_le_exp]
        apply mul_le_mul_of_nonneg_left _ ht
        have : f w.val ≤ j := by unfold f value; exact_mod_cast h
        linarith only [this]
    · rw [zero_mul]; exact (Real.exp_pos _).le
  have ht₂ : p * exp (t * (r - avg f)) ≤ penalty Γ * exp (18*m*t^2) := by
    rw [hp, ← avg_mul]
    have he := fresh_exp hn hΓ hm hc' ht ht'
    have he' : avg (fun w => -f w) = -avg f := by simp [avg]
    rw [he'] at he
    refine le_trans (avg_le ?_) he
    intro w
    unfold X feasible
    split
    · rw [sub_self, zero_mul]; exact (Real.exp_pos _).le
    · next h =>
        rw [sub_zero,one_mul,Real.exp_le_exp]
        apply mul_le_mul_of_nonneg_left _ ht
        have : (r:ℝ) ≤ f w.val := by unfold f value; exact_mod_cast le_of_not_ge h
        linarith only [this]
  have hu' : 0 ≤ u := by rw [hu]; exact avg_nonneg fun _ => feasible_nonneg _ _ _
  have h := mul_le_mul ht₂ ht₁ (mul_nonneg hu' (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  rw [mul_mul_mul_comm,mul_mul_mul_comm (penalty Γ),← Real.exp_add,← Real.exp_add] at h
  convert h using 2 <;> congr 1 <;> ring


lemma cost_gap (hn : 2 ≤ n) (hΓ : m ≤ Γ*n) (hm : m ≤ n.choose 2) (hr : r ≤ Γ*n)
    (hj : j ≤ r) (h : failureProb (Fin n) q j m ≤ 1/2) :
    failureProb (Fin n) q r m ≤ 2 * (penalty Γ)^2 *
      exp (-(1/(144*((Γ:ℝ)+1))) * ((r:ℝ)-j)^2 / n) := by
  let d := (r:ℝ)-j
  let H := ((Γ:ℝ)+1)*n
  let t := d/(72*H)
  have h₁ : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hj)
  have hH : 0 < H := by unfold H; positivity
  have h₂ : d ≤ H := by
    have h' : (r:ℝ) ≤ (Γ:ℝ)*n := by exact_mod_cast hr
    unfold d H; linarith only [h',Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) n]
  have h₃ : (m:ℝ) ≤ H := by
    have hm' : (m:ℝ) ≤ (Γ:ℝ)*n := by exact_mod_cast hΓ
    unfold H; linarith only [hm',Nat.cast_nonneg (α:=ℝ) n]
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/6 := (div_le_iff₀ (by positivity : (0:ℝ) < 72*H)).mpr (by
    linarith only [h₂,hH])
  have h₄ := separated hn hΓ hm q r j ht ht'
  have h₅ : 0 ≤ failureProb (Fin n) q r m := by
    rw [← sub_sub_cancel 1 (failureProb (Fin n) q r m), ← (success_moments q r hm).1]
    have : Nonempty (Fresh (Fin n) m) := by
      apply Fintype.card_pos_iff.mp
      refine lt_of_lt_of_eq (fresh_pos (V:=Fin n) (L:=m) (by simpa [lengthAll])) ?_
      congr!
    apply sub_nonneg.mpr
    refine le_trans (avg_le ?_) (avg_const 1).le
    intro w
    unfold feasible; split <;> norm_num
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ 1 - failureProb (Fin n) q j m by linarith only [h]) h₅)
    (Real.exp_pos (t*d)).le
  have he : 36*m*t^2 ≤ -(1/(144*((Γ:ℝ)+1))) * ((r:ℝ)-j)^2 / n + t*d := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
      (by norm_num : (0:ℝ) ≤ 36)) (sq_nonneg t)).trans ?_
    apply le_of_eq
    have hn' : 0 < (n:ℝ) := by positivity
    unfold t d H
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*d))
  rw [mul_assoc _ (exp _),← Real.exp_add]
  have hw := (hh.trans h₄).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (sq_nonneg _))
  linarith only [hw]


end SparseColours.Early
