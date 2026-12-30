module

public import SparseColours.RepeatEdges

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Repeated

open SparseColours.Occ

variable {V : Type} [Fintype V] {n k d Γ : ℕ} (q : ℕ) [NeZero q] (r : ℕ)

private lemma split_average (hk : k < lengthAll V) (ω : Fresh V k)
    (f : Pair V → ℝ) :
    (∑ e ∈ unavailable ω, f e) = 2 * lengthAll V * avg f -
      2 * ((lengthAll V:ℝ) - k) * avg (fun e : Free ω => f e.val) := by
  have hs : (∑ a : Free ω, f a.val) = (∑ a, f a) - ∑ a ∈ unavailable ω, f a := by
    rw [← sum_sdiff_eq_sub (subset_univ (unavailable ω))]
    exact (sum_subtype _ (by intro a; exact mem_sdiff.trans (and_iff_right (mem_univ _))) f).symm
  have hc : 0 < 2*(lengthAll V:ℝ) - 2*k := by
    have : (k : ℝ) < lengthAll V := by exact_mod_cast hk
    linarith
  have hp : 0 < (lengthAll V:ℝ) := by exact_mod_cast (show 0 < lengthAll V by omega)
  rw [avg,avg,pair_twice,free_count,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_mul,
    Nat.cast_ofNat,hs]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul,
    show (2:ℝ)*(lengthAll V-k) = 2*lengthAll V-2*k by ring,← mul_assoc,
    mul_inv_cancel₀ hc.ne',one_mul]
  ring

def nextFree (f : Graph V → ℝ) (ω : Fresh V k) :=
  avg fun a : Free ω => f (a.val ::ₘ lastGraph 0 ω.val)

private lemma fresh_step_avg (f : Graph V → ℝ) :
    (avg fun ω : Fresh V (k+1) => f (lastGraph 0 ω.val)) =
      avg (nextFree f (k:=k)) := by
  rw [avg_extend]
  simp only [last_extend]
  rfl

private lemma available_avg (q : ℕ) [NeZero q] (n r k d : ℕ) :
    mixedSurvival q n r (k+1) d =
    avg (nextFree (V:=Fin n) (k:=k) (draws (feasible q r) d)) := by
  rw [mixed_eq]
  refine Eq.trans ?_ ((fresh_step_avg (k:=k) (V:=Fin n) (draws (feasible q r) d)).trans ?_)
    <;> congr 1 <;> exact Subsingleton.elim _ _

def usedMass (ω : Fresh V k) (d : ℕ) : ℝ :=
  draws (fun x => ∑ a ∈ unavailable ω, charged q r x a) d (lastGraph 0 ω.val)

lemma used_mass (hk : k < lengthAll V) (ω : Fresh V k) (d : ℕ) :
    usedMass q r ω d =
      2*k*draws (feasible q r) d (lastGraph 0 ω.val) -
      (2 * lengthAll V * draws (feasible q r) (d+1) (lastGraph 0 ω.val) -
      2 * ((lengthAll V:ℝ) - k) *
        nextFree (draws (feasible q r) d) ω) := by
  unfold usedMass
  rw [draws_sum (unavailable ω) (charged q r)]
  simp only [← loss_drawing,sum_sub_distrib,sum_const,nsmul_eq_mul,unavailable_count,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [split_average hk ω]
  rfl

lemma mass_identity (hk : k < n.choose 2) (d : ℕ) :
    (avg fun ω : Fresh (Fin n) k => usedMass q r ω d) =
      2 * ((k:ℝ) * (mixedSurvival q n r k d - mixedSurvival q n r (k+1) d) -
      (n.choose 2:ℝ) * (mixedSurvival q n r k (d+1) - mixedSurvival q n r (k+1) d)) := by
  rw [available_avg,mixed_eq,mixed_eq]
  simp only [used_mass q r (show k < lengthAll (Fin n) by simpa [lengthAll]),
    lengthAll,Fintype.card_fin,avg_sub,mul_avg]
  ring

/-- Each prefix position contributes two orientations to the unavailable set. -/
private lemma charged_count (ω : Fresh V k) (x : Graph V) :
    ∑ a ∈ unavailable ω, charged q r x a =
      2 * ∑ i : Fin k, charged q r x (ω.val i) := by
  unfold unavailable
  rw [sum_biUnion]
  · have h (e : Pair V) : charged q r x (flipPair e) = charged q r x e := by
      simp only [charged,fatal_iff,flipPair]
      simp only [eq_comm]
    simp only [sum_pair (flip_ne _),h,← two_mul,← mul_sum]
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro e hi hj
    simp only [mem_insert,mem_singleton,← same_key] at hi hj
    exact hij (ω.property (hi.symm.trans hj))

/-- The expected number of prefix edges whose repetition causes failure. -/
theorem repeat_count (q : ℕ) [NeZero q] (n r k d : ℕ) (hk : k < n.choose 2) :
    (avg fun ω : Fresh (Fin n) k =>
      draws (fun x => ∑ i : Fin k, charged q r x (ω.val i)) d (edgeBag ω)) =
      (k:ℝ) * (mixedSurvival q n r k d - mixedSurvival q n r (k+1) d) -
      (n.choose 2:ℝ) * (mixedSurvival q n r k (d+1) - mixedSurvival q n r (k+1) d) := by
  have h := mass_identity q r hk d
  simp only [usedMass,charged_count,draws_mul,mul_avg,last_list,add_zero] at h
  unfold edgeBag
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h

theorem repeat_step : RepeatStep := by
  intro Γ n hn q _ r k d hk hΓ S B
  have hz : (avg fun ω : Fresh (Fin n) k => usedMass q r ω d) = 2 * B :=
    mass_identity q r hk d
  have hsurv (x : Graph (Fin n)) : 0 ≤ feasible q r x - feasible q (r-1) x := by
    unfold feasible
    split_ifs <;> first | omega | norm_num
  constructor
  · have hh : 0 ≤ avg fun ω : Fresh (Fin n) k => usedMass q r ω d :=
      avg_nonneg fun ω => draws_nonneg (fun x =>
        sum_nonneg fun a _ => charged_nonneg _ _ _ _) _ _
    linarith only [hh,hz]
  · have ht := avg_le (fun ω : Fresh (Fin n) k => compare_used q r ω d)
    rw [mul_avg] at ht
    have h := ht.trans (mul_le_mul_of_nonneg_left
      (condition_prefix hn hΓ hk.le hsurv d) (by positivity))
    change avg (fun ω : Fresh (Fin n) k => usedMass q r ω d) ≤ _ at h
    rw [hz,draws_sub] at h
    unfold drawSurvival
    unfold penalty at h
    linarith only [h]

end SparseColours.Repeated
