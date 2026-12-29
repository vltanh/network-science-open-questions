module

public import SparseColours.Mass
public import SparseColours.Hitting

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {E : Type} {F G : Multiset E → ℝ}

def backwards (F : Multiset E → ℝ) : ℕ → Multiset E → ℝ
  | 0, _ => 1
  | k+1, x => Real.exp (F x) * mark (fun y _ => backwards F k y) x / (k+1:ℝ)

/-- Mean exponential of the sum of F over the nonempty prefixes in uniform order. -/
def weight (F : Multiset E → ℝ) (x : Multiset E) := backwards F x.card x

@[simp] lemma weight_zero (F : Multiset E → ℝ) : weight F 0 = 1 := rfl

lemma mark_congr {T U : Multiset E → E → ℝ} (x : Multiset E)
    (h : ∀ y e, e ::ₘ y = x → T y e = U y e) : mark T x = mark U x :=
  le_antisymm (mark_le x (fun y e he => (h y e he).le))
    (mark_le x fun y e he => (h y e he).ge)

lemma weight_eq (F : Multiset E → ℝ) (x : Multiset E) :
    (x.card:ℝ) * weight F x = Real.exp (F x) * mark (fun y _ => weight F y) x := by
  cases x using Multiset.induction_on with
  | empty => simp
  | cons a x =>
    have hm : mark (fun y _ => weight F y) (a ::ₘ x) =
        mark (fun y _ => backwards F x.card y) (a ::ₘ x) := by
      refine mark_congr _ ?_
      intro y e h
      have hc := congrArg Multiset.card h
      simp only [Multiset.card_cons,Nat.add_right_cancel_iff] at hc
      simp only [weight,hc]
    rw [hm,Multiset.card_cons,Nat.cast_succ]
    conv_lhs => rw [weight,Multiset.card_cons,backwards]
    field_simp

lemma prior (F : Multiset E → ℝ) (x : Multiset E) :
    mark (fun y _ => weight F y) x = x.card * (Real.exp (-F x) * weight F x) := by
  rw [mul_left_comm,weight_eq,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

lemma weight_nonneg (F : Multiset E → ℝ) (x : Multiset E) : 0 ≤ weight F x := by
  suffices ∀ k x, 0 ≤ backwards F k x from this _ _
  intro k
  induction k with
  | zero => intro x; exact zero_le_one
  | succ k ih =>
    intro y
    rw [backwards]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (mark_nonneg (fun z _ => ih z) _))
      (by positivity)

lemma weight_congr {x : Multiset E} (h : ∀ y ≤ x, F y = G y) : weight F x = weight G x := by
  suffices ∀ k y, y ≤ x → backwards F k y = backwards G k y from this _ _ le_rfl
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro y hy
    rw [backwards,backwards,h y hy]
    congr 2
    refine mark_congr _ fun z e he => ih z ?_
    exact (Multiset.le_cons_self z e).trans (he.symm ▸ hy)

lemma weight_eq_one {x : Multiset E} (h : ∀ y ≤ x, F y = 0) : weight F x = 1 := by
  suffices ∀ k y, y ≤ x → y.card = k → weight F y = 1 from this _ _ le_rfl rfl
  intro k
  induction k with
  | zero =>
    intro y _ hc
    rw [Multiset.card_eq_zero.mp hc,weight_zero]
  | succ k ih =>
    intro y hy hc
    have ha : (y.card:ℝ) ≠ 0 := by rw [hc]; positivity
    apply mul_left_cancel₀ ha
    rw [weight_eq,h _ hy,Real.exp_zero,one_mul,← mark_full (fun _ => 1)]
    refine mark_congr _ fun z e he => ih z ?_ ?_
    · exact (Multiset.le_cons_self z e).trans (he.symm ▸ hy)
    · rw [← he,Multiset.card_cons] at hc
      omega

lemma weight_inc (hf : Monotone F) (h0 : ∀ x, 0 ≤ F x) (x : Multiset E) (a : E) :
    weight F x ≤ weight F (a ::ₘ x) := by
  suffices ∀ k (y : Multiset E), y.card = k → weight F y ≤ weight F (a ::ₘ y) from this _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy
    have ht : mark (fun z _ => weight F z) y ≤ mark (fun z _ => weight F (a ::ₘ z)) y := by
      refine mark_le _ fun z e he => ih z.card ?_ z rfl
      rw [← hy,← he,Multiset.card_cons]
      omega
    have h₁ := Real.exp_monotone (hf (Multiset.le_cons_self y a))
    have h₂ : 1 ≤ Real.exp (F (a ::ₘ y)) := Real.one_le_exp_iff.mpr (h0 _)
    have h₃ := mul_le_mul h₁ ht (mark_nonneg (fun z _ => weight_nonneg F z) _) (Real.exp_pos _).le
    rw [← weight_eq] at h₃
    apply le_of_mul_le_mul_left _ (show 0 < ((a ::ₘ y).card:ℝ) by simp; positivity)
    rw [weight_eq F (a ::ₘ y),mark_cons,mul_add,Multiset.card_cons,Nat.cast_succ,add_mul]
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (weight_nonneg F y)]

lemma weight_mono (hf : Monotone F) (h0 : ∀ x, 0 ≤ F x) : Monotone (weight F) := by
  intro x y h
  obtain ⟨z,rfl⟩ := Multiset.le_iff_exists_add.mp h
  clear h
  induction z using Multiset.induction_on with
  | empty => simp
  | cons a z ih =>
    rw [Multiset.add_cons]
    exact ih.trans (weight_inc hf h0 _ _)

lemma weight_deficit (F : Multiset E → ℝ) (x : Multiset E) :
    mark (fun y e => weight F (e ::ₘ y) - weight F y) x ≤
      x.card * (F x * weight F x) := by
  rw [mark_sub,mark_full,prior,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-F x)) (weight_nonneg F x)]

variable [Fintype E]

lemma draws_erase {T : Multiset E → E → ℝ} {g : Multiset E → ℝ} (m : ℕ)
    (h : ∀ x, mark T x = x.card * g x) :
    draws g (m+1) 0 = draws (fun y => avg (T y)) m 0 := by
  apply mul_left_cancel₀ (by positivity : (m+1:ℝ) ≠ 0)
  rw [← draws_mark, ← draws_mul]
  refine draws_congr _ _ fun y hy => ?_
  simp only [h,hy,Multiset.card_zero,zero_add,Nat.cast_succ]

lemma weight_step (F g : Multiset E → ℝ) (m : ℕ) :
    draws (fun x => weight F x * g x) (m+1) 0 =
      draws (fun y => weight F y * avg fun e => Real.exp (F (e ::ₘ y)) * g (e ::ₘ y)) m 0 := by
  simp only [← mul_avg]
  apply draws_erase
  intro x
  rw [← mul_assoc,weight_eq]
  have hh := mark_mul (Real.exp (F x) * g x) (fun y _ => weight F y) x
  rw [mul_right_comm, ← hh]
  refine mark_congr x fun y e he => ?_
  rw [he,mul_comm]

def continuation (F : Multiset E → ℝ) : ℕ → Multiset E → ℝ
  | 0, _ => 1
  | m+1, x => avg fun e => Real.exp (F (e ::ₘ x)) * continuation F m (e ::ₘ x)

lemma weight_cont (F : Multiset E → ℝ) (k m : ℕ) :
    draws (fun y => weight F y * continuation F k y) m 0 =
      draws (weight F) (m+k) 0 := by
  induction k generalizing m with
  | zero => simp [continuation]
  | succ k ih =>
    simp only [continuation]
    rw [← weight_step F (continuation F k), ih, Nat.succ_add]
    rfl

lemma continuation_total (F : Multiset E → ℝ) (n : ℕ) (x : Multiset E) :
    avg (fun ω : Fin n → E => Real.exp (total F x ω)) =
      Real.exp (F x) * continuation F n x := by
  induction n generalizing x with
  | zero => simp [total,history,continuation]
  | succ n ih =>
    rw [avg_prepend]
    simp only [total_prepend,Real.exp_add,mul_avg,ih,continuation]

lemma total_weight (F : Multiset E → ℝ) (hf : F 0 = 0) (m : ℕ) :
    avg (fun ω : Fin m → E => Real.exp (total F 0 ω)) = draws (weight F) m 0 := by
  rw [continuation_total,hf,Real.exp_zero,one_mul]
  simpa [draws] using weight_cont F m 0

lemma weight_jump (F : Multiset E → ℝ) [Nonempty E] (m : ℕ) :
    draws (weight F) (m+1) 0 - draws (weight F) m 0 =
      draws (fun x => (1 - Real.exp (-F x)) * weight F x) (m+1) 0 := by
  have hh := draws_erase m (prior F)
  simp only [avg_const] at hh
  simp only [sub_mul,one_mul,draws_sub,hh]

lemma draws_product_bound [Nonempty E] (F : Multiset E → ℝ) (h : 0 ≤ F 0) (m : ℕ) :
    draws (weight F) m 0 ≤ 1 + mass (m+1) (fun x => F x * weight F x) := by
  induction m with
  | zero => simp [mass,draws,h]
  | succ m ih =>
    have ht := draws_le (fun x =>
      mul_le_mul_of_nonneg_right (show 1 - Real.exp (-F x) ≤ F x by
        linarith only [Real.add_one_le_exp (-F x)]) (weight_nonneg F x)) (m+1) 0
    rw [← weight_jump] at ht
    rw [mass_succ]
    linarith only [ih,ht]

end SparseColours.Occ
