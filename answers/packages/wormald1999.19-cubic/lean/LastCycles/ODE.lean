module

public import LastCycles.LinearFlow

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

def profile (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) : ℝ → ℝ :=
  if _h : ∀ u, q u ≤ d then
    response (-(#(charged q):ℝ)) 0 (if E = ∅ then 1 else 0) fun x =>
      (∑ u ∈ charged q, profile d E (raise q u) x) +
      coeff d x * ∑ e ∈ E, profile d (E.erase e) (reserve q e) x
  else fun _ => 0
termination_by room d q
decreasing_by
  · exact room_raise _h _
  · exact room_reserve _h _

lemma profile_eq (hq : ∀ u, q u ≤ d) (E : Finset (A × A)) :
    profile d E q = response (-(#(charged q):ℝ)) 0
      (if E = ∅ then 1 else 0) (input (profile d) d E q) := by
  rw [profile,dite_eq_left hq]
  rfl

lemma profile_zero (hq : ¬ ∀ u, q u ≤ d) (E : Finset (A × A)) :
    profile d E q = fun _ => 0 := by rw [profile,dite_eq_right hq]

lemma profile_cont (hd : 1 ≤ d) (E : Finset (A × A)) (q : A → ℕ) :
    Continuous (profile d E q) := by
  induction h : room d q using Nat.strong_induction_on generalizing q E with
  | ind n ih =>
    by_cases hq : ∀ u, q u ≤ d
    · rw [profile_eq hq]
      apply response_cont
      exact (continuous_finsetSum _ (fun u _ => ih _ ((room_raise hq u).trans_eq h) _ _ rfl)).add
        ((coeff_cont hd).mul (continuous_finsetSum _
          (fun e _ => ih _ ((room_reserve hq e).trans_eq h) _ _ rfl)))
    rw [profile_zero hq]
    exact continuous_const

lemma input_zero (hq : ¬ ∀ u, q u ≤ d) (E : Finset (A × A)) :
    input (profile d) d E q = fun _ => 0 := by
  have h₁ (u) : ¬ ∀ a, raise q u a ≤ d :=
    fun hh => hq (fun a => (raise_le _ _ _).trans (hh a))
  have h₂ (e) : ¬ ∀ a, reserve q e a ≤ d :=
    fun hh => hq (fun a => (reserve_le _ _ _).trans (hh a))
  funext x
  simp [input,profile_zero (h₁ _),profile_zero (h₂ _)]

lemma input_cont (hd : 1 ≤ d) (E : Finset (A × A)) (q : A → ℕ) :
    Continuous (input (profile d) d E q) := by
  unfold input
  exact (continuous_finsetSum _ (fun _ _ => profile_cont hd _ _)).add
    ((coeff_cont hd).mul (continuous_finsetSum _ (fun _ _ => profile_cont hd _ _)))

lemma profile_flow (hd : 1 ≤ d) : flow d (profile d (A:=A)) := by
  intro E q
  by_cases hq : ∀ u, q u ≤ d
  · refine ⟨by rw [profile_eq hq,response_value]; simp [hq],?_,fun h => (h hq).elim⟩
    intro x hx
    have hh := response_deriv (input_cont hd E q) (-(#(charged q):ℝ)) 0
      (if E = ∅ then 1 else 0) x
    rw [← profile_eq hq,input,coeff_eq d hx,← add_assoc] at hh
    exact hh
  refine ⟨by simp [profile_zero hq,hq],?_,fun _ _ => congrFun (profile_zero hq E) _⟩
  intro x hx
  rw [profile_zero hq,add_assoc,← coeff_eq d hx]
  change HasDerivAt _ (_ + input (profile d) d E q x) _
  rw [input_zero hq,mul_zero,add_zero]
  exact hasDerivAt_const _ _

/-- Existence of the triangular differential system for all finite label sets. See `prop:flow`. -/
theorem flowExists (d : ℕ) (hd : 2 ≤ d) (A : Type) [Fintype A] :
    ∃ R : Profile A, flow d R := by
  exact ⟨profile d,profile_flow (by omega)⟩

end LastCycles
