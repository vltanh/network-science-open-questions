module

public import Cooling.Survival

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Cooling


variable {V : Type} [Fintype V]

variable {U T : V → Prop} {ss : List (Step V)}

lemma errorNonneg (c : ∀ s ∈ ss, Control U T s) : 0 ≤ leaks ss := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih =>
    rw [leaks]
    exact add_nonneg (c s (by simp)).nonneg (ih fun i h => c i (by simp [h]))

lemma runBound (c : ∀ s ∈ ss, Control U T s) {f : V → ℝ} (hf : ∀ x, f x ≤ 1) :
    ∀ x, run ss f x ≤ 1 := by
  induction ss with
  | nil => exact hf
  | cons s ss ih =>
    have r := c s (by simp)
    exact atMostOne r.pos (fun x => (r.rows x).le) (ih fun i h => c i (by simp [h]))

private lemma carry {s : Step V} {x : V} (q : Control U T s) (nest : ∀ x, T x → U x)
    {g p : V → ℝ} {C : ℝ} (b : 0 ≤ C)
    (h : ∀ y, g y ≤ 1)
    (d : ∀ y, U y → g y ≤ bit (band U T) y * p y + C) (hx : U x) :
    act s.p g x ≤ bit (band U T) x * act (restrict (band U T) s.p) p x + s.error + C := by
  by_cases k : T x
  · have e : ¬band U T x := fun a => a.2 k
    rw [show bit (band U T) x = 0 by simp [bit,e],zero_mul,zero_add]
    apply le_trans _ (add_le_add (q.retain x k) le_rfl)
    have z : C = (∑ y, s.p x y * C) := by rw [← sum_mul,q.rows,one_mul]
    unfold act
    conv_rhs => rhs; rw [z]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (q.pos x y)
    by_cases m : T y
    · have l := d y (nest y m)
      simpa [bit,band,m] using l
    simpa [bit,m] using (h y).trans (le_add_of_nonneg_right b)
  have a : band U T x := ⟨hx,k⟩
  rw [show bit (band U T) x = 1 by simp [bit,a],one_mul]
  apply le_trans _ (add_le_add (add_le_add le_rfl (q.forward x a)) le_rfl)
  have z : C = (∑ y, s.p x y * C) := by rw [← sum_mul,q.rows,one_mul]
  unfold act
  conv_rhs => rhs; rw [z]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases m : U y
  · have l := mul_le_mul_of_nonneg_left (d y m) (q.pos x y)
    by_cases v : T y <;> simpa [restrict,bit,a,band,m,v,mul_add,hx,k] using l
  have l := mul_le_mul_of_nonneg_left ((h y).trans (le_add_of_nonneg_right b)) (q.pos x y)
  simpa [restrict,bit,band,m,mul_add] using l

/-- Propagate the terminal error through a band while accounting for departures from both nested sets. See `lem:leakage`. -/
theorem leakage {V : Type} [Fintype V] {U T : V → Prop} {ss : List (Step V)}
    (c : ∀ s ∈ ss, Control U T s) (nest : ∀ x, T x → U x)
    (f : V → ℝ) (b : ℝ) (hb : 0 ≤ b) (hf : ∀ x, f x ≤ 1) (ht : ∀ x, T x → f x ≤ b)
    (x : V) (hx : U x) :
    run ss f x ≤ bit (band U T) x * alive (band U T) ss x + leaks ss + b := by
  induction ss generalizing x with
  | nil =>
    by_cases e : T x
    · simpa [run,leaks,bit,band,e,hx] using ht x e
    simpa [run,leaks,alive,bit,band,e,hx] using (hf x).trans (le_add_of_nonneg_right hb)
  | cons s ss ih =>
    have q := c s (by simp)
    have d : ∀ i ∈ ss, Control U T i := fun i h => c i (by simp [h])
    have m := carry q nest (p := alive (band U T) ss) (add_nonneg (errorNonneg d) hb)
      (runBound d hf) (fun y i => by rw [← add_assoc]; exact ih d y i) hx
    simpa only [leaks,alive,run,add_assoc] using m

private lemma compRun (xs ys : List (Step V)) (f : V → ℝ) :
    run (xs ++ ys) f = run xs (run ys f) := by
  induction xs with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append,run,ih]

private lemma budget {U G : V → Prop} {b : ℝ} (c : Schedule U G ss b) :
    0 ≤ b ∧ ∀ y, run ss (fun x => 1 - bit G x) y ≤ 1 := by
  induction c with
  | done U =>
    refine ⟨le_rfl, fun i => ?_⟩
    simp only [bit,run]
    split <;> norm_num
  | add one _ ih =>
    refine ⟨add_nonneg (add_nonneg one.radius (errorNonneg one.control)) ih.1,?_⟩
    rw [compRun]
    exact runBound one.control ih.2

/-- Chaining nested phases controls terminal failure from every admitted start. See `thm:cooling`. -/
theorem cooling {V : Type} [Fintype V] {U G : V → Prop} {ss : List (Step V)} {b : ℝ}
    (c : Schedule U G ss b) (x : V) (hx : U x) :
    run ss (fun y => 1 - bit G y) x ≤ b := by
  induction c generalizing x with
  | done U => simp [run,bit,hx]
  | @add U T G ss rest w z r b one tail ih =>
    rw [compRun]
    obtain ⟨l,h⟩ := budget tail
    have p := leakage one.control one.nested _ b l h ih x hx
    refine p.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    by_cases a : band U T x
    · rw [show bit (band U T) x = 1 by simp [bit,a],one_mul]
      have e : w x * (alive (band U T) ss x)^2 ≤ sq w (alive (band U T) ss) :=
        single_le_sum (f := fun i => w i * (alive (band U T) ss i)^2)
          (fun i _ => mul_nonneg (one.pos i) (sq_nonneg _)) (mem_univ x)
      have g := le_of_mul_le_mul_left
        ((e.trans (survival one.path)).trans (one.scale x a).2) (one.scale x a).1
      exact le_of_sq_le_sq g one.radius
    simpa [bit,a] using one.radius

end Cooling
