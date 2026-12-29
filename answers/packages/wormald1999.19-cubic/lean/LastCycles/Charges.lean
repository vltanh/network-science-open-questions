module

public import LastCycles.LimitDefs
public import LastCycles.EdgeCost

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

omit [Fintype A] in
lemma raise_val (q : A → ℕ) (u : A) : raise q u u = q u + 1 := by simp [raise]

omit [Fintype A] in
lemma raise_le (q : A → ℕ) (u y : A) : q y ≤ raise q u y :=
  Nat.le_add_right _ _

omit [Fintype A] in
lemma reserve_le (q : A → ℕ) (e : A × A) (u : A) : q u ≤ reserve q e u :=
  (raise_le q _ _).trans (raise_le _ _ _)

def room (d : ℕ) (q : A → ℕ) := ∑ a, (d+1-q a)

lemma room_raise (hq : ∀ a, q a ≤ d) (u : A) :
    room d (raise q u) < room d q := by
  apply sum_lt_sum (fun a _ => Nat.sub_le_sub_left (raise_le _ _ _) _)
  exact ⟨u,mem_univ _,by rw [raise_val]; have := hq u; omega⟩

lemma room_reserve (hq : ∀ a, q a ≤ d) (e : A × A) :
    room d (reserve q e) < room d q := by
  refine lt_of_le_of_lt ?_ (room_raise hq e.1)
  exact sum_le_sum fun _ _ => Nat.sub_le_sub_left (raise_le _ _ _) _

lemma flow.continuous_at (hr : flow d R) (E : Finset (A × A)) (q : A → ℕ)
    (hx : 0 ≤ x) : ContinuousAt (R E q) x :=
  ((hr E q).2.1 x hx).continuousAt

def coeff (d : ℕ) (x : ℝ) := (poisson d (max x 0))⁻¹

lemma coeff_eq (d : ℕ) (hx : 0 ≤ x) : coeff d x = (poisson d x)⁻¹ := by
  rw [coeff,max_eq_left hx]

lemma coeff_cont (hd : 1 ≤ d) : Continuous (coeff d) := by
  have h : Continuous (poisson d) := continuous_iff_continuousAt.mpr
    fun x => (poisson_deriv _ x).continuousAt
  exact (h.comp (continuous_id.max continuous_const)).inv₀
    (fun _ => (poisson_pos hd (le_max_right _ _)).ne')

def input (R : Profile A) (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (x : ℝ) :=
  (∑ u ∈ charged q, R E (raise q u) x) +
    coeff d x * ∑ e ∈ E, R (E.erase e) (reserve q e) x

lemma flow.diff (hr : flow d R) (E : Finset (A × A)) (q : A → ℕ) (hx : 0 ≤ x) :
    HasDerivAt (R E q) (-(#(charged q):ℝ) * R E q x + input R d E q x) x := by
  rw [input,coeff_eq d hx,← add_assoc]
  exact (hr E q).2.1 x hx

lemma flow.zero (hr : flow d R) (E : Finset (A × A)) (hq : ¬ ∀ a, q a ≤ d) :
    R E q = fun _ => 0 := funext ((hr E q).2.2 hq)

lemma flow.start (hr : flow d R) (E : Finset (A × A)) (hq : ∀ a, q a ≤ d) :
    R E q 0 = if E = ∅ then 1 else 0 := by simp [(hr E q).1,hq]

end LastCycles
