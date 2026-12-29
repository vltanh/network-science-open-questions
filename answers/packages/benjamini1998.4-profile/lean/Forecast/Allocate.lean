module

public import Forecast.Demand

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Forecast

variable {V : Type} [Fintype V]

private lemma drop_compare (r : ℝ) (b : ℕ → ℝ)
    (hr : 0 < r) (hr2 : 2*r^2 = 1) (hb : ∀ i, 0 ≤ b i) (m : ℕ) :
    envelope r b m ≤ 4*(envelope r (drops b) m + b (m+1)) := by
  have key : (1-r)*envelope r b m ≤ envelope r (drops b) m + b (m+1) := by
    induction m with
    | zero =>
      rw [envelope,envelope]
      unfold drops
      nlinarith [hb 0]
    | succ i ih =>
      rw [envelope,envelope]
      unfold drops at *
      linarith [mul_le_mul_of_nonneg_left ih hr.le]
  linarith [mul_le_mul_of_nonneg_right (ratio hr hr2).2 (env_nonneg hr hb m)]

private def extra (r : ℝ) (b f : ℕ → ℝ) (i : ℕ) :=
  if 8 * envelope r (drops b) i < f i then f i else 0

private lemma extra_mass (r : ℝ) (b f : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hd : Antitone b) (hf : ∀ i, 0 ≤ f i)
    (ht : ∀ m n, mass f m n ≤ envelope r b m) (m n : ℕ) :
    mass (extra r b f) m n ≤ 8 * b m := by
  induction n generalizing m with
  | zero => simp only [mass,range_zero,sum_empty]; linarith [hb m]
  | succ n ih =>
    have bstep := hd (Nat.le_succ m)
    by_cases h : 8 * envelope r (drops b) m < f m
    · have point : mass (extra r b f) m (n+1) ≤ mass f m (n+1) := by
        apply sum_le_sum
        intro i _
        unfold extra
        split <;> simp [hf]
      have base := ht m (n+1)
      have hpos : 0 ≤ mass f (m+1) n := sum_nonneg (fun i _ => hf _)
      have hle : f m ≤ mass f m (n+1) := by rw [mass_first]; linarith
      linarith [drop_compare r b hr hr2 hb m]
    · rw [mass_first,show extra r b f m = 0 by simp [extra,h]]
      linarith [ih (m+1)]

private lemma drops_mass (b : ℕ → ℝ) (m n : ℕ) :
    mass (drops b) m n = b m - b (m+n) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_next,ih,Nat.add_succ]
    unfold drops
    ring

private lemma envelope_dom (r : ℝ) (b a : ℕ → ℝ) (hr : 0 < r)
    (h : ∀ i, b i ≤ 2*a i) (i : ℕ) : envelope r b i ≤ 2*envelope r a i := by
  induction i with
  | zero => rw [envelope,envelope]; linarith [h 0]
  | succ i ih =>
    rw [envelope,envelope]
    linarith [mul_le_mul_of_nonneg_left ih hr.le, h (i+1)]

lemma current {r : ℝ} {a : ℕ → ℝ} (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) (i : ℕ) :
    a i ≤ envelope r a i := by
  cases i with
  | zero => rw [envelope]; linarith
  | succ i =>
    rw [envelope]
    exact le_add_of_nonneg_left (mul_nonneg hr.le (env_nonneg hr ha _))

/-- A budget of increments can be distributed across all horizons. See `thm:allocation`. -/
theorem allocation (r : ℝ) (b f : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hd : Antitone b) (hf : ∀ i, 0 ≤ f i)
    (ht : ∀ m n, mass f m n ≤ envelope r b m) :
    ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ m n, mass a m n ≤ b m) ∧
      ∀ j, f j ≤ 16 * envelope r a j := by
  let a (i : ℕ) := drops b i / 2 + extra r b f i / 16
  have hdrop (i : ℕ) : 0 ≤ drops b i := sub_nonneg.mpr (hd (Nat.le_succ i))
  have hextra (i : ℕ) : 0 ≤ extra r b f i := by
    unfold extra
    split
    · exact hf i
    · exact le_rfl
  have ha (i : ℕ) : 0 ≤ a i := by
    unfold a
    linarith [hdrop i,hextra i]
  refine ⟨a,ha,?_,?_⟩
  · intro m n
    have h : mass a m n = mass (drops b) m n / 2 + mass (extra r b f) m n / 16 := by
      unfold mass a
      simp only [sum_add_distrib, div_eq_mul_inv, sum_mul]
    rw [h,drops_mass]
    linarith [extra_mass r b f hr hr2 hb hd hf ht m n,hb (m+n)]
  · intro i
    have dom : envelope r (drops b) i ≤ 2 * envelope r a i :=
      envelope_dom r (drops b) a hr (fun j => by unfold a; linarith [hextra j]) i
    by_cases h : 8 * envelope r (drops b) i < f i
    · have c := current hr ha i
      have e : a i = drops b i/2 + f i/16 := by simp [a,extra,h]
      linarith [hdrop i]
    · linarith

private lemma lag_dom (r : ℝ) (a b : ℕ → ℝ) (hr : 0 < r)
    (hab : ∀ i, a i ≤ b i) (m : ℕ) :
    envelope r a m - a m ≤ envelope r b m - b m := by
  induction m with
  | zero => rw [envelope,envelope]; linarith
  | succ m ih =>
    rw [envelope,envelope]
    have h : envelope r a m ≤ envelope r b m := by linarith [hab m]
    linarith [mul_le_mul_of_nonneg_left h hr.le]

private lemma lag_sum (r : ℝ) (a : ℕ → ℝ) (m n : ℕ) :
    (1-r)*mass (envelope r a) m n =
      envelope r a m - a m + mass a m n - (envelope r a (m+n) - a (m+n)) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_next,mass_next,mul_add,ih,Nat.add_succ,show envelope r a (m+n+1) =
      r * envelope r a (m+n) + a (m+n+1) by rw [envelope]]
    ring

/-- An admissible allocation obeys the interval budget up to a constant. See `lem:reverse`. -/
theorem reverseBudget (r : ℝ) (b a : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (ha : ∀ i, 0 ≤ a i) (ht : ∀ m n, mass a m n ≤ b m) (m n : ℕ) :
    mass (envelope r a) m n ≤ 4 * envelope r b m := by
  have hab (i : ℕ) : a i ≤ b i := by simpa [mass] using ht i 1
  have hpos : 0 ≤ mass (envelope r a) m n :=
    sum_nonneg fun i _ => env_nonneg hr ha _
  linarith [lag_sum r a m n,lag_dom r a b hr hab m, ht m n,current hr ha (m+n),
    mul_le_mul_of_nonneg_right (ratio hr hr2).2 hpos]

end Forecast
