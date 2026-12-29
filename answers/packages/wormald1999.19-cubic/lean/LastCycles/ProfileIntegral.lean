module

public import LastCycles.Uniform
public import LastCycles.ODE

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

open Filter Topology

open intervalIntegral
variable {W B : ℝ → ℝ} {y : ℝ}

def estimate (d k : ℕ) (S : ℝ) (E : Finset (A × A)) (q : A → ℕ)
    (y : ℝ) (B : ℝ → ℝ) (a : Placement A) :=
  travel d S (fun J => y * reward d E q a.2 J)
    (fun J z => B z * reward d E q a.2 J) (duration d k a.1) emptyGraph 0

def solutionValue (R : Profile A) (S : ℝ) (E : Finset (A × A)) (q : A → ℕ)
    (y : ℝ) (B : ℝ → ℝ) :=
  y*R E q S + ∫ z in (0:ℝ)..S, B z * R E q z

lemma estimate_split (d k : ℕ) (S : ℝ) (E : Finset (A × A)) (q : A → ℕ)
    (W B : ℝ → ℝ) (a : Placement A) :
    estimate d k S E q (W S) B a = weightedPrefix d k S E q W B a +
      ((∑ u ∈ charged q, estimate d k S E (raise q u) 0 W a) +
       ∑ e ∈ E, estimate d k S (E.erase e) (reserve q e) 0 (W*coeff d) a) := by
  unfold estimate weightedPrefix
  simp only [zero_mul]
  let U := fun (u : A) (J : Graph (Fin a.1)) (z : ℝ) => W z*reward d E (raise q u) a.2 J
  let V := fun (e : A × A) (J : Graph (Fin a.1)) (z : ℝ) =>
    (W*coeff d) z*reward d (E.erase e) (reserve q e) a.2 J
  have h0 : (fun _ : Graph (Fin a.1) => (0:ℝ)) = 0 := rfl
  rw [h0,← travel_sum d S (charged q) U,← travel_sum d S E V,← travel_add_cost,
    ← travel_plus _ _ (fun J => W S * reward d E q a.2 J) 0 (exposureBill _ _ _ _ _ _) _]
  congr 1
  · funext J; simp
  funext J z
  unfold exposureBill inlet birth U V
  simp only [Pi.mul_apply,← mul_sum]
  ring

lemma flow.contOn (hr : flow d R) (E : Finset (A × A)) (q : A → ℕ) (S : ℝ) :
    ContinuousOn (R E q) (Set.Icc 0 S) :=
  fun _ hx => (hr.continuous_at E q hx.1).continuousWithinAt

lemma flow.input_contOn (hr : flow d R) (hd : 1 ≤ d)
    (E : Finset (A × A)) (q : A → ℕ) (S : ℝ) :
    ContinuousOn (input R d E q) (Set.Icc 0 S) :=
  (continuousOn_finsetSum _ (fun _ _ => hr.contOn _ _ _)).add
    ((coeff_cont hd).continuousOn.mul (continuousOn_finsetSum _ (fun _ _ => hr.contOn _ _ _)))

lemma split_integral (hr : flow d R) (hd : 1 ≤ d) (hS : 0 ≤ S)
    (E : Finset (A × A)) (q : A → ℕ) (hw : Continuous W) :
    (∫ z in (0:ℝ)..S, W z * input R d E q z) =
      (∑ u ∈ charged q, solutionValue R S E (raise q u) 0 W) +
      ∑ e ∈ E, solutionValue R S (E.erase e) (reserve q e) 0 (W * coeff d) := by
  let U := fun (u : A) (z : ℝ) => W z*R E (raise q u) z
  let V := fun (e : A × A) (z : ℝ) => (W*coeff d) z*R (E.erase e) (reserve q e) z
  have hu (u) (_ : u ∈ charged q) : ContinuousOn (U u) (Set.Icc 0 S) :=
    hw.continuousOn.mul (hr.contOn _ _ _)
  have hv (e) (_ : e ∈ E) : ContinuousOn (V e) (Set.Icc 0 S) :=
    (hw.mul (coeff_cont hd)).continuousOn.mul (hr.contOn _ _ _)
  have he : (fun z => W z * input R d E q z) =
      fun z => (∑ u ∈ charged q, U u z) + ∑ e ∈ E, V e z := by
    funext z
    simp only [input,U,V,Pi.mul_apply,← mul_sum]
    ring
  change (∫ z in (0:ℝ)..S, (fun t => W t * input R d E q t) z) = _
  rw [he,integral_add ((continuousOn_finsetSum _ hu).intervalIntegrable_of_Icc hS)
    ((continuousOn_finsetSum _ hv).intervalIntegrable_of_Icc hS),
    integral_finsetSum (f:=U) (fun u h => (hu u h).intervalIntegrable_of_Icc hS),
    integral_finsetSum (f:=V) (fun e h => (hv e h).intervalIntegrable_of_Icc hS)]
  simp only [solutionValue,zero_mul,zero_add]
  rfl

lemma solution_split (hr : flow d R) (hh : Horizon d k S)
    (E : Finset (A × A)) (q : A → ℕ) (hw : Continuous W) (hb : Continuous B)
    (hw' : ∀ x, HasDerivAt W ((#(charged q):ℝ) * W x - B x) x) :
    solutionValue R S E q (W S) B = W 0 * R E q 0 +
      ((∑ u ∈ charged q, solutionValue R S E (raise q u) 0 W) +
      ∑ e ∈ E, solutionValue R S (E.erase e) (reserve q e) 0 (W * coeff d)) := by
  rw [solutionValue,← split_integral hr hh.degree hh.pos E q hw]
  exact weighted_integral hh.pos (hr.contOn E q S) (hr.input_contOn hh.degree E q S)
    hb (fun _ hx => hr.diff E q hx) hw hw'

lemma estimate_limit (hh : Horizon d k S) (hr : flow d R)
    (he : oriented E) (q : A → ℕ) (y : ℝ) (hb : Continuous B) :
    Tendsto (estimate d k S E q y B) (large A) (𝓝 (solutionValue R S E q y B)) := by
  induction ht : room d q using Nat.strong_induction_on generalizing E q y B with
  | ind n ih =>
    by_cases hq : ∀ u, q u ≤ d
    · obtain ⟨W,hw,hws,hw'⟩ := backward_weight hb (#(charged q)) S y
      subst y
      rw [solution_split hr hh E q hw hb hw']
      have h₁ := tendsto_finsetSum (charged q) fun a _ =>
        ih _ ((room_raise hq a).trans_eq ht) he _ 0 hw rfl
      have h₂ := tendsto_finsetSum E fun e _ =>
        ih _ ((room_reserve hq e).trans_eq ht)
          (he.subset (erase_subset e E)) _ 0 (hw.mul (coeff_cont hh.degree)) rfl
      refine ((weighted_limit hh he q hr hw hb hw').add (h₁.add h₂)).congr' ?_
      exact .of_forall fun a => (estimate_split d k S E q W B a).symm
    have hz (a : Placement A) : estimate d k S E q y B a = 0 := by
      unfold estimate
      simp only [reward_dead hq, mul_zero]
      exact travel_zero d S _ _ _
    rw [solutionValue,hr.zero E hq]
    simp only [mul_zero,integral_zero,add_zero]
    exact tendsto_const_nhds.congr' (.of_forall fun a => (hz a).symm)

lemma prefix_limit (hh : Horizon d k S) (hr : flow d R)
    (he : oriented E) (q : A → ℕ) :
    Tendsto (fun a : Placement A => runTo d (reward d E q a.2) S
      (duration d k a.1) emptyGraph 0) (large A) (𝓝 (R E q S)) := by
  have ht := estimate_limit hh hr he q 1 (B:=fun _ => 0) continuous_const
  simp only [solutionValue,one_mul,zero_mul,integral_zero,add_zero] at ht
  apply ht.congr'
  apply large_iff.mpr
  filter_upwards [eventually_ge_atTop k,(base_grows hh.scale).eventually_ge_atTop
    (100*d^2)] with n hn hm
  intro f
  simp only [estimate,one_mul,zero_mul]
  exact travel_no_cost (hh.stage hn hm) hm _ _ _

end LastCycles
