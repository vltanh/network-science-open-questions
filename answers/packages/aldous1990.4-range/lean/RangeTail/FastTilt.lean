module

public import RangeTail.Bridge
public import RangeTail.Starts

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

namespace Fast

variable {V Ω : Type}

/-- The coordinates in the opposite order on the observed word. -/
def rev (X : ℕ → Ω → V) (m i : ℕ) : Ω → V := X (m-1-i)

/-- The states observed before index j. -/
def seen (X : ℕ → Ω → V) (j : ℕ) (ω : Ω) : Finset V :=
  (range j).image fun i => X i ω

/-- A first arrival in the target has weight one. All other arrivals have weight x. -/
def price (X : ℕ → Ω → V) (B : Finset V) (x : ℝ) (j : ℕ) (ω : Ω) (v : V) : ℝ :=
  if v ∈ B ∧ v ∉ seen X j ω then 1 else x

variable [Fintype V]

/-- Conditional mean of the price on departure from index i. -/
def row (X : ℕ → Ω → V) (B : Finset V) (P : V → V → ℝ) (x : ℝ)
    (ω : Ω) (i : ℕ) : ℝ :=
  ∑ v, P (X i ω) v * price X B x (i+1) ω v

def payoff (X : ℕ → Ω → V) (B : Finset V) (P : V → V → ℝ) (x : ℝ)
    (l : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ range l, price X B x (i+1) ω (X (i+1) ω) / row X B P x ω i

variable {X : ℕ → Ω → V} {P : V → V → ℝ} {B : Finset V} {x : ℝ}
  {m i l : ℕ} {ω η : Ω}

omit [Fintype V] in
lemma price_bounds (hx : x ≤ 1) (v : V) : x ≤ price X B x i ω v ∧ price X B x i ω v ≤ 1 := by
  unfold price
  split <;> simp [hx]

lemma row_bounds (h : ∀ v, Law (P v)) (hx : x ≤ 1) :
    x ≤ row X B P x ω i ∧ row X B P x ω i ≤ 1 := by
  have r := h (X i ω)
  constructor
  · calc
      x = ∑ v, P (X i ω) v * x := by rw [← sum_mul, r.total, one_mul]
      _ ≤ _ := sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (price_bounds hx v).1 (r.nonneg v)
  · apply le_trans _ r.total.le
    exact sum_le_sum fun v _ =>
      mul_le_of_le_one_right (r.nonneg v) (price_bounds hx v).2

omit [Fintype V] in
lemma price_known (v : V) : Known X i (fun ω => price X B x i ω v) := by
  intro ω η he
  have h : seen X i ω = seen X i η :=
    image_congr fun j hj => he j (mem_range.mp hj)
  simp only [price,h]

lemma row_known : Known X (i+1) (fun ω => row X B P x ω i) := by
  intro ω η he
  unfold row
  refine sum_congr rfl fun v _ => ?_
  rw [he i (by omega)]
  exact congrArg (P (X i η) v * ·) (price_known (B := B) (x := x) v ω η he)

lemma payoff_known : Known X (l+1) (payoff X B P x l) := by
  intro ω η he
  unfold payoff
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have ha : ∀ j < i+1, X j ω = X j η := fun j hj => he j (by omega)
  rw [he (i+1) (by omega)]
  exact congrArg₂ (· / ·) (price_known (B := B) (x := x) (X (i+1) η) ω η ha)
    (row_known (B := B) (P := P) (x := x) ω η ha)

lemma payoff_nonneg (h : ∀ v, Law (P v)) (hx : 0 < x) (hx' : x ≤ 1) :
    0 ≤ payoff X B P x l ω := by
  apply prod_nonneg
  exact fun i _ => div_nonneg (hx.le.trans (price_bounds hx' _).1)
    (hx.le.trans (row_bounds h hx').1)

variable [Fintype Ω] {μ : Ω → ℝ} {π : V → ℝ}

/-- Conditional transition tests, without a requirement on the initial law. -/
def Steps (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (P : V → V → ℝ) : Prop :=
  ∀ i, i+1 < m → ∀ f : Ω → ℝ, Known X (i+1) f → ∀ v,
    ∑ ω, μ ω * f ω * (hit (X (i+1) ω) v : ℝ) =
      ∑ ω, μ ω * f ω * P (X i ω) v

lemma forwardSteps (h : Walk μ X m π P (fun _ => False)) : Steps μ X m P := by
  intro i hi f hf v
  simpa [trans] using h.step (i+1) hi f hf v

lemma reverseSteps (h : Walk μ X m π P (fun _ => False)) : Steps μ (rev X m) m P := by
  intro i hi f hf v
  let j := m-1-(i+1)
  have hj : j+1 = m-1-i := by dsimp [j]; omega
  have hf' : Future X m (j+1) f := by
    intro ω η he
    apply hf
    intro t ht
    apply he (m-1-t) <;> omega
  have hh := h.reverse_step (i := j) (by omega) f hf' v
  simp only [trans,Nat.succ_ne_zero,or_self,ite_false] at hh
  rw [hj] at hh
  exact hh

/-- A predictable multiplier can be tested against a single normalized step. -/
lemma payoff_step (hs : Steps μ X m P) (hp : ∀ v, Law (P v))
    (hl : l+1 < m) (B : Finset V) (hx : 0 < x) (hx' : x ≤ 1)
    (a : Ω → ℝ) (ha : Known X (l+1) a) :
    ∑ ω, μ ω * (a ω * payoff X B P x (l+1) ω) =
      ∑ ω, μ ω * (a ω * payoff X B P x l ω) := by
  let f (v : V) (ω : Ω) :=
    (a ω * payoff X B P x l ω) * price X B x (l+1) ω v / row X B P x ω l
  have hf (v : V) : Known X (l+1) (f v) := by
    intro ω η he
    exact congrArg₂ (· / ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (ha ω η he)
      (payoff_known (P := P) (B := B) (x := x) ω η he))
      (price_known (B := B) (x := x) v ω η he))
      (row_known (P := P) (B := B) (x := x) ω η he)
  calc
    _ = ∑ ω, ∑ v, μ ω * f v ω * (hit (X (l+1) ω) v : ℝ) := by
      refine sum_congr rfl fun ω _ => ?_
      rw [sum_eq_single_of_mem (X (l+1) ω) (mem_univ _) (by
        intro v _ hv
        simp [hit,Ne.symm hv])]
      simp only [hit,ite_true,Nat.cast_one,mul_one,f,payoff,prod_range_succ]
      ring
    _ = ∑ ω, ∑ v, μ ω * f v ω * P (X l ω) v := by
      rw [sum_comm, sum_comm (f := fun ω v => μ ω * f v ω * P (X l ω) v)]
      exact sum_congr rfl (fun v _ => hs _ hl _ (hf v) v)
    _ = ∑ ω, μ ω * (a ω * payoff X B P x l ω) := by
      refine sum_congr rfl fun ω _ => ?_
      have hr : 0 < row X B P x ω l := hx.trans_le (row_bounds hp hx').1
      let c := μ ω * (a ω * payoff X B P x l ω) / row X B P x ω l
      calc
        _ = ∑ v, c * (P (X l ω) v * price X B x (l+1) ω v) := by
          refine sum_congr rfl fun v _ => ?_
          unfold c f
          ring
        _ = c * row X B P x ω l := by rw [← mul_sum]; rfl
        _ = _ := div_mul_cancel₀ _ hr.ne'

/-- With the discount strictly positive, the normalized product has mean one. -/
lemma mean_payoff (h : Law μ) (hs : Steps μ X m P) (hp : ∀ v, Law (P v))
    (hl : l < m) (B : Finset V) (hx : 0 < x) (hx' : x ≤ 1) :
    ∑ ω, μ ω * payoff X B P x l ω = 1 := by
  induction l with
  | zero => simpa [payoff] using h.total
  | succ l ih =>
    have hh := payoff_step hs hp hl B hx hx' (fun _ => 1) (fun _ _ _ => rfl)
    simp only [one_mul] at hh
    exact hh.trans (ih (by omega))

end Fast
end RangeTail
