module

public import SparseColours.Means
public import SparseColours.Fresh
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {E A : Type} [Fintype E] [Fintype A] {L j : ℕ}

/-- Sum of expectations on the empty prefix and the successive words of length below L. -/
def mass (L : ℕ) (f : Multiset E → ℝ) : ℝ := ∑ m ∈ range L, draws f m 0

lemma draws_le {f g : Multiset E → ℝ} (h : ∀ x, f x ≤ g x) (m : ℕ) (x : Multiset E) :
    draws f m x ≤ draws g m x := by
  induction m generalizing x with
  | zero => exact h x
  | succ m ih => exact avg_le fun e => ih (e ::ₘ x)

lemma draws_congr {f g : Multiset E → ℝ} (m : ℕ) (x : Multiset E)
    (h : ∀ y, y.card = x.card + m → f y = g y) : draws f m x = draws g m x := by
  induction m generalizing x with
  | zero => exact h x rfl
  | succ m ih =>
    rw [draws, draws]
    exact congrArg avg (funext fun e => ih (e ::ₘ x) fun y hy =>
      h y (by simp only [Multiset.card_cons] at hy; omega))

lemma draws_add (f g : Multiset E → ℝ) (m : ℕ) (x : Multiset E) :
    draws (fun y => f y + g y) m x = draws f m x + draws g m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [draws,ih,avg_add]

lemma draws_sub (f g : Multiset E → ℝ) (m : ℕ) (x : Multiset E) :
    draws (fun y => f y - g y) m x = draws f m x - draws g m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [draws,ih,avg_sub]

lemma draws_mul (a : ℝ) (f : Multiset E → ℝ) (m : ℕ) (x : Multiset E) :
    draws (fun y => a * f y) m x = a * draws f m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [draws,ih,mul_avg]

lemma draws_avg (f : Multiset E → A → ℝ) (m : ℕ) (x : Multiset E) :
    draws (fun y => avg (f y)) m x = avg (fun i => draws (fun y => f y i) m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [draws,ih]
    exact avg_comm _

omit [Fintype A] in
lemma draws_sum (s : Finset A) (f : Multiset E → A → ℝ) (m : ℕ) (x : Multiset E) :
    draws (fun y => ∑ i ∈ s, f y i) m x = ∑ i ∈ s, draws (fun y => f y i) m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [draws,ih,avg_sum]

lemma draws_succ (f : Multiset E → ℝ) (m : ℕ) (x : Multiset E) :
    draws f (m+1) x = draws (fun y => avg fun e => f (e ::ₘ y)) m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    exact congrArg avg (funext fun e => ih (e ::ₘ x))

lemma draws_const [Nonempty E] (a : ℝ) (m : ℕ) (x : Multiset E) :
    draws (fun _ => a) m x = a := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [draws,ih,avg_const]

lemma mass_le {f g : Multiset E → ℝ} (L : ℕ) (h : ∀ x, f x ≤ g x) : mass L f ≤ mass L g :=
  sum_le_sum fun m _ => draws_le h m 0

lemma mass_congr {f g : Multiset E → ℝ} (L : ℕ)
    (h : ∀ x, x.card < L → f x = g x) : mass L f = mass L g :=
  sum_congr rfl fun m hm => draws_congr m 0 fun y hy =>
    h y (by simpa only [hy,Multiset.card_zero,zero_add] using mem_range.mp hm)

lemma mass_nonneg {f : Multiset E → ℝ} (L : ℕ) (h : ∀ x, 0 ≤ f x) : 0 ≤ mass L f :=
  sum_nonneg fun m _ => draws_nonneg h m 0

lemma mass_mono {f : Multiset E → ℝ} (h : ∀ x, 0 ≤ f x) {K L : ℕ} (hK : K ≤ L) :
    mass K f ≤ mass L f :=
  sum_le_sum_of_subset_of_nonneg (range_mono hK) fun m _ _ => draws_nonneg h m 0

lemma mass_add (L : ℕ) (f g : Multiset E → ℝ) :
    mass L (fun y => f y + g y) = mass L f + mass L g := by
  simp only [mass,draws_add,sum_add_distrib]

lemma mass_sub (L : ℕ) (f g : Multiset E → ℝ) :
    mass L (fun y => f y - g y) = mass L f - mass L g := by
  simp only [mass,draws_sub,sum_sub_distrib]

lemma mass_mul (L : ℕ) (a : ℝ) (f : Multiset E → ℝ) :
    mass L (fun y => a * f y) = a * mass L f := by
  simp only [mass,draws_mul,mul_sum]

lemma mass_avg (L : ℕ) (f : Multiset E → A → ℝ) :
    mass L (fun y => avg (f y)) = avg fun a => mass L (fun y => f y a) := by
  simp only [mass,draws_avg,avg_sum]

omit [Fintype A] in
lemma mass_sum (L : ℕ) (s : Finset A) (f : Multiset E → A → ℝ) :
    mass L (fun y => ∑ a ∈ s, f y a) = ∑ a ∈ s, mass L (fun y => f y a) := by
  simp only [mass,draws_sum]
  rw [sum_comm]

lemma mass_zero (L : ℕ) : mass L (fun _ : Multiset E => (0:ℝ)) = 0 := by
  let f := fun _ : Multiset E => (0:ℝ)
  simpa using mass_mul L 0 f

lemma mass_succ (L : ℕ) (f : Multiset E → ℝ) :
    mass (L+1) f = mass L f + draws f L 0 := sum_range_succ _ _

lemma integral_step (L : ℕ) (f : Multiset E → ℝ) :
    mass L (fun y => avg fun e => f (e ::ₘ y)) + f 0 = mass (L+1) f := by
  unfold mass
  conv_rhs => rw [sum_range_succ']
  simp only [← draws_succ,draws]

lemma telescope (L : ℕ) (f : Multiset E → ℝ) :
    mass L (fun y => (avg fun e => f (e ::ₘ y)) - f y) = draws f L 0 - f 0 := by
  rw [mass_sub]
  linarith only [integral_step L f, mass_succ L f]

/-- Sum over choices of one occurrence, passing the remaining multiset to the test. -/
def mark (T : Multiset E → E → ℝ) (x : Multiset E) : ℝ :=
  (x.map fun e => T (x.erase e) e).sum

omit [Fintype E] in
@[simp] lemma mark_zero (T : Multiset E → E → ℝ) : mark T 0 = 0 := by
  simp [mark]

omit [Fintype E] in
lemma mark_cons (T : Multiset E → E → ℝ) (a : E) (x : Multiset E) :
    mark T (a ::ₘ x) = T x a + mark (fun y e => T (a ::ₘ y) e) x := by
  simp only [mark,Multiset.map_cons,Multiset.erase_cons_head,Multiset.sum_cons]
  congr 2
  exact Multiset.map_congr rfl fun e he => by
    rw [Multiset.erase_cons_tail_of_mem he]

omit [Fintype E] in
lemma mark_le {T U : Multiset E → E → ℝ} (x : Multiset E)
    (h : ∀ y e, e ::ₘ y = x → T y e ≤ U y e) : mark T x ≤ mark U x :=
  Multiset.sum_map_le_sum_map _ _ fun _ he => h _ _ (Multiset.cons_erase he)

omit [Fintype E] in
lemma mark_nonneg {T : Multiset E → E → ℝ} (h : ∀ x e, 0 ≤ T x e) (x : Multiset E) :
    0 ≤ mark T x := by
  induction x using Multiset.induction_on generalizing T with
  | empty => simp
  | cons a x ih =>
    rw [mark_cons]
    exact add_nonneg (h _ _) (ih (fun y e => h _ _))

omit [Fintype E] in
lemma mark_add (T U : Multiset E → E → ℝ) (x : Multiset E) :
    mark (fun y e => T y e + U y e) x = mark T x + mark U x :=
  Multiset.sum_map_add

omit [Fintype E] in
lemma mark_sub (T U : Multiset E → E → ℝ) (x : Multiset E) :
    mark (fun y e => T y e - U y e) x = mark T x - mark U x :=
  Multiset.sum_map_sub

omit [Fintype E] in
lemma mark_mul (a : ℝ) (T : Multiset E → E → ℝ) (x : Multiset E) :
    mark (fun y e => a * T y e) x = a * mark T x :=
  Multiset.sum_map_mul_left

omit [Fintype E] in
lemma mark_full (f : Multiset E → ℝ) (x : Multiset E) :
    mark (fun y e => f (e ::ₘ y)) x = x.card * f x := by
  unfold mark
  rw [Multiset.map_congr (t := x) (g := fun _ => f x) rfl
    (fun e he => by simp only [Multiset.cons_erase he])]
  simp

lemma draws_mark (T : Multiset E → E → ℝ) (m : ℕ) :
    draws (mark T) (m+1) 0 = (m+1:ℝ) * draws (fun x => avg (T x)) m 0 := by
  induction m generalizing T with
  | zero => simp only [draws,mark_cons,mark_zero,add_zero,Nat.cast_zero,zero_add,one_mul]
  | succ m ih =>
    rw [draws_succ]
    simp only [mark_cons,avg_add]
    rw [draws_add, draws_avg (fun y a => mark (fun z e => T (a ::ₘ z) e) y)]
    simp only [ih]
    rw [mul_avg, ← draws_avg, ← draws_succ (fun x => avg (T x)) m 0, Nat.cast_succ]
    ring

lemma mass_mark (L : ℕ) {T : Multiset E → E → ℝ} (h : ∀ y e, 0 ≤ T y e) :
    mass L (mark T) ≤ L * mass (L-1) (fun x => avg (T x)) := by
  cases L with
  | zero => simp [mass]
  | succ L =>
    rw [Nat.succ_sub_one,mass,sum_range_succ',draws,mark_zero,add_zero,mass,mul_sum]
    apply sum_le_sum
    intro m hm
    rw [draws_mark]
    apply mul_le_mul_of_nonneg_right _ (draws_nonneg (fun y => avg_nonneg (h y)) _ _)
    have hml := mem_range.mp hm
    exact_mod_cast show m+1 ≤ L+1 by omega

end SparseColours.Occ
