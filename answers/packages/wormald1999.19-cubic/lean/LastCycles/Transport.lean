module

public import LastCycles.SmoothWeight
public import LastCycles.Conditional

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

variable {P Q : Graph V → ℝ} {U W : Graph V → ℝ → ℝ}

/-- Terminal value plus the exposure integral over the prefix. -/
def travel (d : ℕ) (S : ℝ) (P : Graph V → ℝ) (U : Graph V → ℝ → ℝ) :
    ℕ → Graph V → ℝ → ℝ
  | 0, G, _ => P G
  | t+1, G, x => if S ≤ x then P G else
      stepSize d G * U G x + mean d G (fun J => travel d S P U t J (x+stepSize d G))

lemma travel_end (d : ℕ) (P : Graph V → ℝ) (U : Graph V → ℝ → ℝ) (t : ℕ)
    (G : Graph V) (hS : S ≤ x) :
    travel d S P U t G x = P G := by cases t <;> simp [travel,hS]

lemma travel_plus (d : ℕ) (S : ℝ) (P Q : Graph V → ℝ) (U W : Graph V → ℝ → ℝ)
    (t : ℕ) (G : Graph V) (x : ℝ) :
    travel d S (fun J => P J + Q J) (fun J y => U J y + W J y) t G x =
      travel d S P U t G x + travel d S Q W t G x := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    simp only [travel,ih]
    split
    · rfl
    rw [mean_plus _ _ (fun J => travel d S P U t J _) (fun J => travel d S Q W t J _)]
    ring

lemma travel_scale (d : ℕ) (S c : ℝ) (P : Graph V → ℝ) (U : Graph V → ℝ → ℝ)
    (t : ℕ) (G : Graph V) (x : ℝ) :
    travel d S (fun J => c * P J) (fun J y => c * U J y) t G x =
      c * travel d S P U t G x := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    simp only [travel,ih]
    split
    · rfl
    rw [mean_scale _ _ _ (fun J => travel d S P U t J _)]
    ring

lemma travel_zero (d : ℕ) (S : ℝ) (t : ℕ) (G : Graph V) (x : ℝ) :
    travel d S 0 0 t G x = 0 := by
  have h := travel_scale d S 0 0 0 t G x
  simp only [zero_mul] at h
  exact h

lemma travel_sum {A : Type} (d : ℕ) (S : ℝ) (L : Finset A)
    (U : A → Graph V → ℝ → ℝ) (t : ℕ) (G : Graph V) (x : ℝ) :
    travel d S 0 (fun J z => ∑ a ∈ L, U a J z) t G x =
      ∑ a ∈ L, travel d S 0 (U a) t G x := by
  induction t generalizing G x with
  | zero => simp [travel]
  | succ t ih =>
    simp only [travel,ih]
    by_cases h : S ≤ x
    · simp [h]
    simp only [ite_eq_right h]
    rw [mean_sum _ _ _ (fun a J => travel d S 0 (U a) t J _),mul_sum,sum_add_distrib]

lemma travel_add_cost (d : ℕ) (S : ℝ) (U W : Graph V → ℝ → ℝ) (t : ℕ) (G : Graph V)
    (x : ℝ) :
    travel d S 0 (fun J z => U J z + W J z) t G x =
      travel d S 0 U t G x + travel d S 0 W t G x := by
  have h := travel_plus d S 0 0 U W t G x
  rw [show (fun J => (0:Graph V → ℝ) J + (0:Graph V → ℝ) J) = 0 from zero_add _] at h
  exact h

lemma travel_no_cost (s : Stage d (M+t) G) (hM : 100*d^2 ≤ M)
    (P : Graph V → ℝ) (S x : ℝ) :
    travel d S P 0 t G x = runTo d P S t G x := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    rw [travel,runTo]
    by_cases hx : S ≤ x
    · simp [hx,not_lt.mpr hx]
    rw [ite_eq_right hx,ite_eq_left ⟨s.live,lt_of_not_ge hx⟩]
    simp only [Pi.zero_apply,mul_zero,zero_add,mean]
    congr 1
    exact sum_congr rfl fun _ hp => ih (s.next (hM.trans (Nat.le_add_right _ _)) hp) _

lemma early_charge (d t : ℕ) (G : Graph V) (S x : ℝ) :
    0 ≤ track d early t G (S-x) :=
  track_nonneg _ _ _ _ (fun J z => by unfold early; split <;> norm_num)

lemma early_step (s : Stage d i G) (S x : ℝ) (t : ℕ) :
    mean d G (fun J => track d early t J (S-(x+stepSize d G))) =
      track d early (t+1) G (S-x) := by
  rw [track,ite_eq_left s.live,← sub_add_eq_sub_sub,mean]

end LastCycles
