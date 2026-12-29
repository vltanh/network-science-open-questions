module

public import SparseColours.Uniform

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] (q : ℕ) [NeZero q]

lemma empty_active (hq : 3 ≤ q) : active q (0 : Graph V) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  apply identify_fails q hq _ u hu
  exact ⟨fun _ => 0, 0, by simp [dropAt,cost], by simp⟩

lemma zero_active (hq : 3 ≤ q) (r : ℕ) : activity q r (0 : Graph V) = 0 := by
  simp [active_at,fraction,empty_active q hq]

def gain (r : ℕ) (W : Graph V → ℝ) (x : Graph V) (e : Pair V) :=
  if opt q (e ::ₘ x) ≤ r then W (e ::ₘ x) - W x else 0

lemma gain_bound (r : ℕ) {W B : Graph V → ℝ}
    (h : ∀ x, mark (gain q r W) x ≤ (x.card:ℝ) * B x)
    (h0 : 0 ≤ B 0) (L : ℕ) :
    mass L (fun x => avg (gain q r W x)) ≤ mass (L+1) B := by
  have hh (m : ℕ) :
      draws (fun x => avg (gain q r W x)) m 0 ≤ draws B (m+1) 0 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m+1:ℝ))
    rw [← draws_mark,← draws_mul]
    refine (draws_le h _ _).trans_eq ?_
    refine draws_congr _ _ fun y hy => ?_
    simp only [hy,Multiset.card_zero,zero_add,Nat.cast_succ]
  refine (sum_le_sum (s := range L) fun m _ => hh m).trans ?_
  rw [mass,sum_range_succ',draws]
  exact le_add_of_nonneg_right h0

lemma gain_mark (r : ℕ) (W : Graph V → ℝ) (x : Graph V) :
    mark (gain q r W) x = if opt q x ≤ r then
      mark (fun y e => W (e ::ₘ y) - W y) x else 0 := by
  split
  · rename_i h
    exact mark_congr _ fun _ _ he => by simp [gain,he,h]
  · rename_i h
    have hh : mark (gain q r W) x = mark (fun _ _ => 0) x :=
      mark_congr _ fun _ _ he => by simp [gain,he,h]
    rw [hh,mark_full (fun _ => 0),mul_zero]

lemma gain_exp (hq : 3 ≤ q) (r L : ℕ) (t : ℝ) :
    let W := weight (fun y : Graph V => t * stage q r y)
    mass L (fun x => avg (gain q r W x)) ≤
      t * mass (L+1) (fun x => activity q r x * W x) := by
  intro W
  rw [← mass_mul]
  refine gain_bound q r (fun x => ?_) (by simp [zero_active q hq]) L
  rw [gain_mark]
  split
  · rename_i h
    simpa only [W,activity,feasible,ite_eq_left h,mul_one,mul_assoc] using
      weight_deficit (fun y => t * stage q r y) x
  · rename_i h
    simp [activity,feasible,h]

theorem exponential_occupation (Γ : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      avg (fun ω : Fin L → Pair V => Real.exp (t * total (activity q r) 0 ω)) ≤ 2 := by
  obtain ⟨K,hK,h⟩ := increasing_occupation Γ
  let t := 1 / (2*K)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,?_⟩
  intro V _ hn q _ hq r L hL
  let _ := pair_nonempty hn
  let W := weight (fun y : Graph V => t * stage q r y)
  have hw : Monotone W := weight_mono
    (fun _ _ h => mul_le_mul_of_nonneg_left (stage_mono q r h) ht.le)
    (fun x => mul_nonneg ht.le (stage_nonneg q r x))
  let B := mass (L+1) (fun x => activity q r x * W x)
  have hh : B ≤ K * (1 + t * B) :=
    (h hn q hq r L hL W hw zero_le_one).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (gain_exp q hq r L t)) hK.le)
  have hkt : t * K = 1/2 := by unfold t; field_simp
  have hb := mul_le_mul_of_nonneg_left hh ht.le
  rw [← mul_assoc,hkt] at hb
  have h0 : t * activity q r (0 : Graph V) = 0 := by simp [zero_active q hq]
  have hu := total_weight (fun y : Graph V => t * activity q r y) h0 L
  simp only [total,← mul_sum] at hu
  unfold total
  rw [hu]
  refine (draws_product_bound _ h0.ge L).trans ?_
  have he (x : Graph V) : t * activity q r x *
        weight (fun y => t * activity q r y) x = t * (activity q r x * W x) := by
    by_cases hx : opt q x ≤ r
    · have hw' : weight (fun y => t * activity q r y) x = W x := by
        apply weight_congr
        intro y hy
        simp [activity,feasible,(opt_mono q hy).trans hx]
      rw [hw',mul_assoc]
    · simp [activity,feasible,hx]
  simp only [he,mass_mul]
  change 1 + t * B ≤ 2
  linarith only [hb]

lemma second {I : Type} [Fintype I] {t : ℝ} (ht : 0 < t) {f : I → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hm : avg (fun ω => Real.exp (t * f ω)) ≤ 2) :
    avg (fun ω => f ω ^ 2) ≤ 4/t^2 := by
  have h (ω : I) : t^2 * f ω ^ 2 ≤ 2 * Real.exp (t * f ω) := by
    have h' := Real.pow_div_factorial_le_exp _ (mul_nonneg ht.le (hf ω)) 2
    norm_num [Nat.factorial,mul_pow] at h'
    linarith only [h']
  have hh := avg_le h
  rw [mul_avg,mul_avg] at hh
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh,hm]

theorem capped_variance (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      variance (fun ω : Fin L → Pair V => total (feasible q r) 0 ω) ≤ C * L := by
  obtain ⟨t,ht,he⟩ := exponential_occupation Γ
  refine ⟨4/t^2,by positivity,?_⟩
  intro V _ hn q _ hq r L hL
  cases L with
  | zero => simp [variance,total,history]
  | succ L =>
    have hh := second ht (f:=fun ω : Fin L → Pair V => total (activity q r) 0 ω)
      (fun _ => sum_nonneg fun _ _ => activity_nonneg _ _ _) (he hn q hq r L (by omega))
    rw [Nat.cast_succ,mul_comm _ ((L:ℝ)+1)]
    exact (hit_variance q hn r L 0).trans (mul_le_mul_of_nonneg_left hh (by positivity))

end SparseColours.Occ
