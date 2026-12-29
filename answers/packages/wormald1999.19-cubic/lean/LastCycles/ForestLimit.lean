module

public import LastCycles.InitialScale

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} {E F : Finset (A × A)} {a b i : ℕ} {e : A × A} {v : A}
variable [Fintype A] {q : A → ℕ} {R : Profile A} {x : ℝ} {d l j m : ℕ}
open Filter Topology

lemma Forest.tends (f : Forest E a b) (hd : 2 ≤ d) (hr : flow d R) (h : full E q) :
    Tendsto (normalizedFlow d R E q) atTop (𝓝 (weightAt E q a)) := by
  induction hy : room d q using Nat.strong_induction_on generalizing E a b q with
  | ind n ih =>
    rcases eq_empty_or_nonempty E with he|he
    · rw [f.unit he]
      subst E
      exact blank_limit hd hr h
    by_cases hq : ∀ v, q v ≤ d
    · obtain ⟨g,hg,hs⟩ := f.drops
      have hh (v : A) : Tendsto (normalizedFlow d R E (raise q v)) atTop (𝓝 0) := by
        have hx := ih _ ((room_raise hq v).trans_eq hy) f (h.bonus v) rfl
        rwa [weightAt,ite_eq_right (h.strict v)] at hx
      have hm (e) (h' : e ∈ E) :
          Tendsto (normalizedFlow d R (E.erase e) (reserve q e)) atTop
            (𝓝 (weightAt (E.erase e) (reserve q e) (g e))) := by
        obtain ⟨b',h₁⟩ := hg e h'
        exact ih _ ((room_reserve hq e).trans_eq hy) h₁ (h.delete h') rfl
      have ht := (tendsto_finsetSum (charged q) (fun v _ => hh v)).add
        (tendsto_finsetSum E hm)
      rw [sum_const_zero,zero_add,f.weighted_sum hs] at ht
      refine stable_limit (f.decay_pos he h) (damping_limit hd E q) ht ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using
        normalized_deriv hd hr E q hx
    have hm : ¬minimal E q := fun hh => hq fun v =>
      (Nat.le_add_right _ _).trans ((hh v).le.trans hd)
    rw [weightAt,ite_eq_right hm]
    refine tendsto_const_nhds.congr' (.of_forall fun x => ?_)
    rw [normalizedFlow,hr.zero E hq,mul_zero]

lemma full_perimeter (l : ℕ) : full (perimeter l) (fun _ => 0) := by
  intro u
  rw [zero_add,load_perimeter]

lemma minimal_perimeter (l : ℕ) : minimal (perimeter l) (fun _ => 0) := by
  intro u
  rw [zero_add,load_perimeter]

lemma zero_charge_diff (hr : flow d R) (E : Finset (A × A)) (hx : 0 ≤ x) :
    HasDerivAt (R E (fun _ => 0))
      (coeff d x * ∑ e ∈ E, R (E.erase e) (reserve (fun _ => 0) e) x) x := by
  have hh : charged (fun _ : A => 0) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => (Nat.lt_irrefl _) ((mem_filter.mp h).2)
  have hh' := hr.diff E (fun _ => 0) hx
  rwa [input,hh,card_empty,Nat.cast_zero,neg_zero,zero_mul,sum_empty,zero_add,zero_add] at hh'

lemma child_sum_limit (hd : 2 ≤ d) (hr : flow d R)
    (h : full E q) (hm : minimal E q)
    (hf : ∀ e ∈ E, Forest (E.erase e) a 1) :
    Tendsto (fun x => ∑ e ∈ E, normalizedFlow d R (E.erase e) (reserve q e) x)
      atTop (𝓝 ((#E:ℝ) * a)) := by
  have hh (e) (he : e ∈ E) :
      Tendsto (normalizedFlow d R (E.erase e) (reserve q e)) atTop (𝓝 (a:ℝ)) := by
    have hh := (hf e he).tends hd hr (h.delete he)
    rwa [weightAt,ite_eq_left ((minimal_delete he).mpr hm)] at hh
  have hx := tendsto_finsetSum E hh
  rwa [sum_const,nsmul_eq_mul] at hx

lemma normalized_jump (hd : 2 ≤ d) (hr : flow d R) (hE : #E = Fintype.card A)
    (hx : 0 ≤ x) :
    x^(#E) * deriv (R E (fun _ => 0)) x =
      (x * (poisson (d-1) x / poisson d x))^(#E) *
        ∑ e ∈ E, normalizedFlow d R (E.erase e) (reserve (fun _ => 0) e) x := by
  rw [(zero_charge_diff hr E hx).deriv,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hp := poisson_pos (by omega : 1 ≤ d) hx
  have hh := poisson_pos (by omega : 1 ≤ d-1) hx
  rw [normalizedFlow,← rescale_birth hd _ he hx,← hE,rescale,mul_pow,div_pow]
  field_simp

lemma jump_limit (hd : 2 ≤ d) (hr : flow d R) (hE : #E = Fintype.card A)
    (h : full E (fun _ => 0)) (hm : minimal E (fun _ => 0))
    (hf : ∀ e ∈ E, Forest (E.erase e) a 1) :
    Tendsto (fun x : ℝ => x^(#E) * deriv (R E (fun _ => 0)) x)
      atTop (𝓝 (((d:ℝ)-1)^(#E) * ((#E:ℝ)*a))) := by
  refine (((ratio_lead (by omega : 1 ≤ d)).pow #E).mul
    (child_sum_limit hd hr h hm hf)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using
    (normalized_jump hd hr hE hx).symm

end LastCycles
