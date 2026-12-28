module

public import TupleAgreement.Opposite

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X A I : Type} [Fintype X] [Fintype I]

private def tail (t : ℕ) : ℚ := 1/↑(t+1)
private def gap (t : ℕ) : ℚ := tail t - tail (t+1)
private def gate (a t : ℕ) : ℚ := if a ≤ t+1 then 1 else 0

private theorem gapPos (t : ℕ) : 0 ≤ gap t := by
  unfold gap tail
  apply sub_nonneg.mpr
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos (t+1)) (by exact_mod_cast Nat.succ_pos t),one_mul,one_mul]
  exact_mod_cast Nat.le_succ (t+1)

private theorem partialTail {a : ℕ} (ha : 0 < a) (L : ℕ) :
    (∑ t ∈ range L, if a ≤ t+1 then gap t else 0) =
      if a ≤ L+1 then 1/(a:ℚ) - tail L else 0 := by
  induction L with
  | zero =>
    by_cases h : a ≤ 1
    · have heq : a = 1 := by omega
      simp [heq,tail]
    · simp [h]
  | succ L ih =>
    rw [sum_range_succ,ih]
    by_cases h : a ≤ L+1
    · have h' : a ≤ L+1+1 := by omega
      rw [ite_eq_left h,ite_eq_left h,ite_eq_left h']
      unfold gap
      ring
    by_cases h' : a ≤ L+1+1
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_left h']
      have he : a = L+1+1 := by omega
      simp [he,tail]
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h']
    simp

private theorem coefficient {a b L : ℕ} (ha : 0 < a) (ha' : a ≤ L) (hb' : b ≤ L) :
    1 / (↑(max a b):ℚ) =
      tail L + ∑ t ∈ range L, gap t * (gate a t * gate b t) := by
  have hpos := ha.trans_le (le_max_left a b)
  have hbound : max a b ≤ L+1 := (max_le ha' hb').trans (Nat.le_succ _)
  have hs := partialTail hpos L
  rw [ite_eq_left hbound] at hs
  rw [show (1:ℚ) / ↑(max a b) = tail L +
      ∑ t ∈ range L, if max a b ≤ t+1 then gap t else 0 by linarith]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  simp only [max_le_iff]
  by_cases h : a ≤ t+1 <;> by_cases k : b ≤ t+1 <;> simp [gate,h,k]

private theorem positives (m : ℕ) (u : I → X → A) (w : I → ℚ) :
    0 ≤ ∑ i, ∑ j, w i*w j*raw m (u i) (u j) := by
  have he :
      ∑ p : Panel X m, (∑ i, w i * vote (u i) p)^2 =
        ∑ i, ∑ j, w i*w j*raw m (u i) (u j) := by
    simp only [sq,sum_mul_sum]
    simp only [raw,signed,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
  rw [← he]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- The larger-marginal index is a positive semidefinite kernel, `thm:kernel`. -/
theorem kernel {X A I : Type} [Fintype X] [Fintype I] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (u : I → X → A) (h : ∀ i, proper (u i)) (w : I → ℚ) :
    0 ≤ ∑ i : I, ∑ j : I, w i * w j * index m (u i) (u j) .larger := by
  let c := fun i => #(active m (u i))
  let L := Fintype.card (Panel X m)
  have hs : 0 ≤ tail L * (∑ i, ∑ j, w i*w j*raw m (u i) (u j)) +
      ∑ t ∈ range L, gap t * (∑ i, ∑ j,
        (w i * gate (c i) t)*(w j * gate (c j) t)*raw m (u i) (u j)) :=
    add_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (positives m u w))
      (sum_nonneg fun t _ => mul_nonneg (gapPos t)
        (positives m u (fun i => w i * gate (c i) t)))
  refine hs.trans (le_of_eq ?_)
  simp only [mul_sum]
  rw [sum_comm (s:=range L),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=range L),← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he := coefficient (a:=c i) (b:=c j) (L:=L)
    (positiveActive hm hn (h i)) (card_le_univ _) (card_le_univ _)
  rw [index,maxCard,div_eq_mul_one_div,he,mul_add,mul_sum,mul_add,mul_sum]
  congr 1
  · ring
  exact sum_congr rfl fun t _ => by ring

end TupleAgreement
