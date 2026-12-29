module

public import RangeTail.Marks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

variable {V Ω : Type}

/-- Agreement on an interval of observation indices. -/
def Agree (X : ℕ → Ω → V) (l r : ℕ) (ω η : Ω) : Prop :=
  ∀ j, l ≤ j → j < r → X j ω = X j η

/-- A function of the observations from i through the final index m-1. -/
def Future (X : ℕ → Ω → V) (m i : ℕ) (f : Ω → ℝ) : Prop :=
  ∀ ω η, Agree X i m ω η → f ω = f η

variable {X : ℕ → Ω → V} {i j m : ℕ}

lemma Known.mono {B : Type} {f : Ω → B} (h : Known X i f) (hij : i ≤ j) :
    Known X j f := fun ω η he => h ω η fun t ht => he t (by omega)

lemma Future.mono {f : Ω → ℝ} (h : Future X m j f) (hij : i ≤ j) :
    Future X m i f := fun ω η he => h ω η fun t ht => he t (by omega)

private lemma agree_eq (ω η : Ω) :
    Agree X i m ω = Agree X i m η ↔ Agree X i m ω η := by
  constructor
  · intro h
    rw [h]
    exact fun _ _ _ => rfl
  · intro h
    funext ζ
    exact propext ⟨fun he t ht hm => (h t ht hm).symm.trans (he t ht hm),
      fun he t ht hm => (h t ht hm).trans (he t ht hm)⟩

variable [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {π : V → ℝ}
  {P : V → V → ℝ} {R : ℕ → Prop}

lemma Walk.shorten (h : Walk μ X m π P R) (hi : i ≤ m) : Walk μ X i π P R :=
  ⟨h.toLaw,h.stationaryLaw,h.rowLaw,h.balance,fun t ht => h.step t (by omega)⟩

lemma Walk.trans_balance (h : Walk μ X m π P R) (t : ℕ) (x y : V) :
    π x * trans π P R t x y = π y * trans π P R t y x := by
  unfold trans
  split
  · exact mul_comm _ _
  · exact h.balance _ _

lemma Walk.trans_total (h : Walk μ X m π P R) (t : ℕ) (x : V) :
    ∑ y, trans π P R t x y = 1 := by
  by_cases ht : t = 0 ∨ R t
  · simp [trans, ht, h.stationaryLaw.total]
  · simp [trans, ht, (h.rowLaw x).total]

lemma Walk.invariant (h : Walk μ X m π P R) (t : ℕ) (y : V) :
    ∑ x, π x * trans π P R t x y = π y := by
  simp_rw [h.trans_balance t _ y]
  rw [← mul_sum, h.trans_total, mul_one]

lemma sum_hits (W : Ω → ℝ) (Y : Ω → V) (f : V → ℝ) :
    ∑ ω, W ω * f (Y ω) = ∑ x, (∑ ω, W ω * (hit (Y ω) x : ℝ)) * f x := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp [hit]

lemma Walk.restart (h : Walk μ X m π P R) {r : ℕ} (hr : r = 0 ∨ R r)
    (f : Ω → ℝ) (hf : Known X r f) (hi : r ≤ i) (hm : i < m) (v : V) :
    ∑ ω, μ ω * f ω * (hit (X i ω) v : ℝ) = (∑ ω, μ ω * f ω) * π v := by
  induction i, hi using Nat.le_induction generalizing v with
  | base =>
    rw [h.step r hm f hf, sum_mul]
    simp [trans, hr]
  | succ i hi ih =>
    rw [h.step _ hm f (hf.mono (by omega))]
    simp only [Nat.add_sub_cancel]
    rw [sum_hits (fun ω => μ ω * f ω) (X i) (fun x => trans π P R (i+1) x v)]
    simp_rw [ih (by omega), mul_assoc]
    rw [← mul_sum, h.invariant]

lemma Walk.marginal (h : Walk μ X m π P R) (hi : i < m) (v : V) :
    ∑ ω, μ ω * (hit (X i ω) v : ℝ) = π v := by
  simpa [h.total] using h.restart (Or.inl rfl) (fun _ => 1) (fun _ _ _ => rfl)
    (Nat.zero_le i) hi v

private lemma Walk.cylinder_zero (h : Walk μ X m π P R) (A : Ω → ℝ)
    (ha : Known X (i+1) A)
    (h0 : ∀ v, ∑ ω, μ ω * A ω * (hit (X i ω) v : ℝ) = 0)
    (η : Ω) (hij : i+1 ≤ j) (hjm : j ≤ m) :
    ∑ ω, μ ω * A ω * (if Agree X i j ω η then 1 else 0) = 0 := by
  induction j, hij using Nat.le_induction with
  | base =>
    have he (ω : Ω) : Agree X i (i+1) ω η ↔ X i ω = X i η := by
      exact ⟨fun h => h _ le_rfl (by omega), fun h t ht ht' => by
        rw [show t = i by omega, h]⟩
    simpa [he, hit] using h0 (X i η)
  | succ j hij ih =>
    let C (ω : Ω) := if Agree X i j ω η then (1:ℝ) else 0
    have hc : Known X j (fun ω => A ω * C ω) := by
      intro ω η' h'
      have he : Agree X i j ω η ↔ Agree X i j η' η := by
        exact ⟨fun hh t ht ht' => (h' t ht').symm.trans (hh t ht ht'),
          fun hh t ht ht' => (h' t ht').trans (hh t ht ht')⟩
      unfold C
      simp only [ha.mono hij ω η' h', he]
    have he (ω : Ω) : Agree X i (j+1) ω η ↔ Agree X i j ω η ∧ X j ω = X j η := by
      constructor
      · intro h'
        exact ⟨fun t ht ht' => h' t ht (by omega), h' _ (by omega) (by omega)⟩
      · rintro ⟨h1,h2⟩ t ht ht'
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht') with rfl | hl
        · exact h2
        · exact h1 t ht hl
    calc
      _ = ∑ ω, μ ω * (A ω * C ω) * (hit (X j ω) (X j η) : ℝ) := by
        refine sum_congr rfl fun ω _ => ?_
        by_cases h' : Agree X i j ω η <;> simp [he, C, h', hit]
      _ = ∑ ω, μ ω * (A ω * C ω) * trans π P R j (X (j-1) ω) (X j η) :=
        h.step _ hjm _ hc _
      _ = (∑ ω, μ ω * A ω * C ω) * trans π P R j (X (j-1) η) (X j η) := by
        rw [sum_mul]
        refine sum_congr rfl fun ω _ => ?_
        by_cases h' : Agree X i j ω η
        · rw [h' (j-1) (by omega) (by omega), mul_assoc (μ ω) (A ω) (C ω)]
        · simp [C,h']
      _ = 0 := by unfold C; rw [ih (by omega), zero_mul]

lemma Walk.future_zero (h : Walk μ X m π P R) (hi : i < m) (A : Ω → ℝ)
    (ha : Known X (i+1) A)
    (h0 : ∀ v, ∑ ω, μ ω * A ω * (hit (X i ω) v : ℝ) = 0)
    (f : Ω → ℝ) (hf : Future X m i f) :
    ∑ ω, μ ω * f ω * A ω = 0 := by
  let g := Agree X i m
  have hg (ω : Ω) (_ : ω ∈ univ) : g ω ∈ univ.image g := mem_image_of_mem _ (mem_univ _)
  rw [← sum_fiberwise_of_maps_to hg]
  apply sum_eq_zero
  intro t ht
  obtain ⟨η,_,rfl⟩ := mem_image.mp ht
  have h1 := h.cylinder_zero A ha h0 η hi (le_refl m)
  calc
    _ = (∑ ω, μ ω * A ω * (if Agree X i m ω η then 1 else 0)) * f η := by
      rw [sum_filter, sum_mul]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h' : Agree X i m ω η
      · simp [g, agree_eq, h', hf ω η h']
        ring
      · simp [g, agree_eq, h']
    _ = 0 := by rw [h1, zero_mul]

/-- Joint mass at a pair of consecutive observations. -/
lemma Walk.pair_mass (h : Walk μ X m π P R) (hi : i+1 < m) (x y : V) :
    ∑ ω, μ ω * (hit (X i ω) x : ℝ) * (hit (X (i+1) ω) y : ℝ) =
      π x * trans π P R (i+1) x y := by
  have hk : Known X (i+1) (fun ω => (hit (X i ω) x : ℝ)) :=
    fun ω η he => by simp only [he i (by omega)]
  rw [h.step _ hi _ hk, ← h.marginal (show i < m by omega) x, sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hx : X i ω = x <;> simp [hit, hx]

lemma Walk.reverse_step (h : Walk μ X m π P R) (hi : i+1 < m)
    (f : Ω → ℝ) (hf : Future X m (i+1) f) (v : V) :
    ∑ ω, μ ω * f ω * (hit (X i ω) v : ℝ) =
      ∑ ω, μ ω * f ω * trans π P R (i+1) (X (i+1) ω) v := by
  let A (ω : Ω) := (hit (X i ω) v : ℝ) - trans π P R (i+1) (X (i+1) ω) v
  have ha : Known X (i+1+1) A := by
    intro ω η he
    unfold A
    rw [he i (by omega), he (i+1) (by omega)]
  have h0 (y : V) : ∑ ω, μ ω * A ω * (hit (X (i+1) ω) y : ℝ) = 0 := by
    unfold A
    simp only [mul_sub, sub_mul, sum_sub_distrib]
    rw [h.pair_mass hi v y, h.trans_balance, ← h.marginal hi y, sum_mul, sub_eq_zero]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hy : X (i+1) ω = y <;> simp [hit,hy]
  have hr := h.future_zero hi A ha h0 f hf
  simp only [A, mul_sub, sum_sub_distrib, sub_eq_zero] at hr
  exact hr

lemma Walk.reverse_restart (h : Walk μ X m π P R) {r : ℕ}
    (hir : i < r) (hr : R r) (hrj : r ≤ j) (hj : j < m)
    (f : Ω → ℝ) (hf : Future X m j f) (v : V) :
    ∑ ω, μ ω * f ω * (hit (X i ω) v : ℝ) = ∑ ω, μ ω * f ω * π v := by
  let A (ω : Ω) := (hit (X i ω) v : ℝ) - π v
  have ha : Known X r A := by
    intro ω η he
    unfold A
    rw [he i hir]
  have h0 (y : V) : ∑ ω, μ ω * A ω * (hit (X r ω) y : ℝ) = 0 := by
    rw [h.restart (Or.inr hr) A ha le_rfl (by omega)]
    simp only [A, mul_sub, sum_sub_distrib, h.marginal (show i < m by omega), ← sum_mul,
      h.total, one_mul, sub_self, zero_mul]
  have hu := h.future_zero (i := r) (by omega) A (ha.mono (by omega)) h0 f (hf.mono hrj)
  simp only [A, mul_sub, sum_sub_distrib, sub_eq_zero] at hu
  exact hu

/-- The transition probabilities across u ordinary steps. -/
def kernel (P : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => hit x y
  | u+1, x, y => ∑ z, kernel P u x z * P z y

lemma Walk.kernel_law (h : Walk μ X m π P R) (u : ℕ) (x : V) : Law (kernel P u x) := by
  induction u with
  | zero =>
    constructor
    · intro y
      rw [kernel]
      positivity
    · simp [kernel]
  | succ u ih =>
    constructor
    · intro y
      rw [kernel]
      exact sum_nonneg fun z _ => mul_nonneg (ih.nonneg z) ((h.rowLaw z).nonneg y)
    · simp only [kernel]
      rw [sum_comm]
      simpa only [← mul_sum, fun z => (h.rowLaw z).total, mul_one] using ih.total

private lemma kernel_comp {u : ℕ} (f : Ω → ℝ) (Y Z : Ω → V)
    (h : ∀ x, ∑ ω, μ ω * f ω * (hit (Y ω) x : ℝ) =
      ∑ ω, μ ω * f ω * kernel P u (Z ω) x) (v : V) :
    ∑ ω, μ ω * f ω * P (Y ω) v =
      ∑ ω, μ ω * f ω * kernel P (u+1) (Z ω) v := by
  rw [sum_hits (fun ω => μ ω * f ω) Y (fun z => P z v)]
  simp_rw [h, sum_mul]
  rw [sum_comm]
  simp only [kernel, mul_sum, mul_assoc]

/-- A stretch of ordinary steps from i through j, with the starting state unrestricted. -/
def Clear (R : ℕ → Prop) (i j : ℕ) : Prop := ∀ r, i < r → r ≤ j → ¬ R r

lemma Walk.predict (h : Walk μ X m π P R) (i u : ℕ) (ht : i+u < m)
    (hR : Clear R i (i+u)) (f : Ω → ℝ) (hf : Known X (i+1) f) (v : V) :
    ∑ ω, μ ω * f ω * (hit (X (i+u) ω) v : ℝ) =
      ∑ ω, μ ω * f ω * kernel P u (X i ω) v := by
  induction u generalizing v with
  | zero => simp [kernel]
  | succ u ih =>
    rw [← Nat.add_assoc] at ht hR ⊢
    have h1 : ¬ R (i+u+1) := hR _ (by omega) le_rfl
    rw [h.step _ ht f (hf.mono (by omega))]
    simp only [trans, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, h1,
      ite_false, Nat.add_sub_cancel]
    exact kernel_comp f (X (i+u)) (X i)
      (ih (by omega) (fun r hr hr' => hR r hr (by omega))) v

lemma Walk.reverse_predict (h : Walk μ X m π P R) (i u : ℕ) (ht : i+u < m)
    (hR : Clear R i (i+u)) (f : Ω → ℝ) (hf : Future X m (i+u) f) (v : V) :
    ∑ ω, μ ω * f ω * (hit (X i ω) v : ℝ) =
      ∑ ω, μ ω * f ω * kernel P u (X (i+u) ω) v := by
  induction u generalizing i v with
  | zero => simp [kernel]
  | succ u ih =>
    rw [show i + (u+1) = i+1+u by omega] at ht hR hf ⊢
    have h1 : ¬ R (i+1) := hR _ (by omega) (by omega)
    rw [h.reverse_step (i := i) (by omega) f (hf.mono (by omega))]
    simp only [trans, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, h1, ite_false]
    exact kernel_comp f (X (i+1)) (X (i+1+u))
      (ih _ ht (fun r hr hr' => hR r (by omega) hr') hf) v

end RangeTail
