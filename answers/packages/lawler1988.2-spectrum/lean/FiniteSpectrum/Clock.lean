module

public import FiniteSpectrum.Time

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

variable {d l : ℕ} {r : ℝ}

lemma sink_const (hl : 0 < l) (a : ℝ) : sink (fun _ : Sites d l => a) = a := by
  have h : (l : ℝ) ≠ 0 := by positivity
  simp only [sink, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma read_const (hl : 0 < l) (a : ℝ) (i : ℕ) :
    read (fun _ : Sites d l => a) i = a := by
  simp [read, sink_const hl]

lemma read_step (hl : 0 < l) (r : ℝ) (B : (Sites d l → ℝ) → ℝ)
    (f : Sites d l → ℝ) (i : ℕ) :
    read (step r B f) i = B f + r * read f (i+1) := by
  by_cases hi : i < d
  · rw [read, dite_eq_left hi]
    rfl
  · have hn : ¬ i+1 < d := by omega
    rw [read, dite_eq_right hi, read, dite_eq_right hn]
    exact sink_const (d := d) hl (B f + r * sink f)

lemma stepDiff (hl : 0 < l) (r : ℝ) (B : (Sites d l → ℝ) → ℝ)
    (f : Sites d l → ℝ) (i j t : ℕ) :
    read ((step r B)^[t] f) i - read ((step r B)^[t] f) j =
      r^t * (read f (i+t) - read f (j+t)) := by
  induction t generalizing i j with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', read_step hl, read_step hl,
      add_sub_add_left_eq_sub, ← mul_sub, ih, pow_succ',
      show i+1+t = i+t.succ by omega, show j+1+t = j+t.succ by omega, mul_assoc]

def index : Sites d l → ℕ
  | .inl i => i.val
  | .inr _ => d

lemma stepIndex (hl : 0 < l) (r : ℝ) (B : (Sites d l → ℝ) → ℝ)
    (f : Sites d l → ℝ) (x : Sites d l) :
    step r B f x = read (step r B f) (index x) := by
  cases x with
  | inl i => simp [index,read,i.isLt]
  | inr j =>
    rw [index, read_step hl, read, dite_eq_right (show ¬ d+1 < d by omega)]
    rfl

/-- Follow a pair of clock positions into the terminal block. `lem:clock` -/
theorem clockForgets {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    (r : ℝ) (B : (Sites d l → ℝ) → ℝ) :
    forgets (step r B) d := by
  intro f x y
  have e (x : Sites d l) (n : ℕ) (hn : 0 < n) :
      (step r B)^[n] f x = read ((step r B)^[n] f) (index x) := by
    cases n with
    | zero => omega
    | succ t => rw [Function.iterate_succ_apply', stepIndex hl r B _ x]
  rw [e x d hd, e y d hd]
  apply sub_eq_zero.mp
  rw [stepDiff hl,read,dite_eq_right (show ¬index x + d < d by omega),
    read,dite_eq_right (show ¬index y + d < d by omega),sub_self,mul_zero]

lemma read_add (f g : Sites d l → ℝ) (i : ℕ) :
    read (fun x => f x + g x) i = read f i + read g i := by
  by_cases h : i < d <;> simp [read,h,sink,sum_add_distrib,add_div]

lemma read_mul (a : ℝ) (f : Sites d l → ℝ) (i : ℕ) :
    read (fun x => a * f x) i = a * read f i := by
  by_cases h : i < d <;> simp [read,h,sink,← mul_sum, mul_div_assoc]

lemma read_le {f g : Sites d l → ℝ} (h : ∀ x, f x ≤ g x) (i : ℕ) :
    read f i ≤ read g i := by
  unfold read
  split
  · apply h
  · exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => h (.inr j)) (by positivity)

lemma tick_index (f : Sites d l → ℝ) (x : Sites d l) : tick f x = read f (index x+1) := by
  cases x with
  | inl i => rfl
  | inr j => simp [index,read,tick]

lemma kernel (hl : 0 < l) (hr : 0 ≤ r) {B : (Sites d l → ℝ) → ℝ}
    {μ : Sites d l → ℝ} (hs : ∀ x, 0 < μ x) (hn : ∑ x, μ x = 1)
    (hc : B (fun _ => 1) = 1-r)
    (hm : ∀ {f g}, (∀ x, f x ≤ g x) → B f ≤ B g)
    (ha : ∀ f g, B (fun x => f x + g x) = B f + B g)
    (hf : ∀ a f, B (fun x => a * f x) = a * B f)
    (hi : ∀ f, avg μ (step r B f) = avg μ f) :
    Stationary (step r B) μ := by
  refine ⟨hs,hn,?_,?_,?_,?_,hi⟩
  · intro x
    rw [step,tick_index,read_const hl,hc]
    ring
  · intro f g h x
    simp only [step,tick_index]
    exact add_le_add (hm h) (mul_le_mul_of_nonneg_left (read_le h _) hr)
  · intro f g x
    simp only [step,tick_index,read_add,ha]
    ring
  · intro a f x
    simp only [step,tick_index,read_mul,hf]
    ring

lemma avg_step (r : ℝ) (B : (Sites d l → ℝ) → ℝ) {μ : Sites d l → ℝ}
    (hn : ∑ x, μ x = 1) (f : Sites d l → ℝ) :
    avg μ (step r B f) = B f + r * avg μ (tick f) := by
  unfold avg step
  simp only [mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
  rw [mul_sum]
  exact congrArg _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end FiniteSpectrum
