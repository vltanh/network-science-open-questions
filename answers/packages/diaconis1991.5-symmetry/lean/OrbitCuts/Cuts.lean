module

public import OrbitCuts.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace OrbitCuts

/-- Invariance of the expected load in `lem:invariant`. -/
theorem invariant {X E : Type} [Fintype X] (p : X → ℝ) (R : X → X → E → ℝ)
    (e f : E) (σ : Equiv.Perm X) (hp : ∀ x, p (σ x) = p x)
    (hs : ∀ x y, R (σ x) (σ y) f = R x y e) : load p R e = load p R f := by
  unfold load
  apply Fintype.sum_equiv σ
  intro x
  apply Fintype.sum_equiv σ
  intro y
  rw [hs, hp x, hp y]

private lemma total {X E : Type} [Fintype X] (p : X → ℝ)
    (R : X → X → E → ℝ) (T : Finset E) :
    ∑ e ∈ T, load p R e = ∑ x, ∑ y, p x * p y * ∑ e ∈ T, R x y e := by
  unfold load
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [mul_sum]

private lemma boundary {X : Type} [Fintype X] (p : X → ℝ)
    (hn : ∑ x, p x = 1) (S : Finset X) :
    (∑ x, ∑ y, p x * p y * (if separated S x y then (1:ℝ) else 0)) =
      2 * mass p S * (1 - mass p S) := by
  have hc : ∑ x ∈ Sᶜ, p x = 1 - mass p S := by
    unfold mass
    rw [← hn]
    exact eq_sub_of_add_eq (sum_compl_add_sum S p)
  let u := fun x => if x ∈ S then p x else 0
  let v := fun x => if x ∈ Sᶜ then p x else 0
  have hu : ∑ x, u x = mass p S := by simp [u, mass, sum_ite_mem]
  have hv : ∑ x, v x = 1 - mass p S := by
    unfold v
    rw [sum_ite_mem, univ_inter, hc]
  have term : ∀ x y, p x * p y * (if separated S x y then (1:ℝ) else 0) =
      u x * v y + v x * u y := by
    intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [separated, u, v, hx, hy]
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_mul, hu, hv]
  ring

/-- Pass from orbit totals to a stationary cut estimate in `thm:orbit`. -/
theorem orbitBound {X E I : Type} [Fintype X] [Fintype E] [Nonempty E]
    (p : X → ℝ) (R : X → X → E → ℝ) (o : E → I)
    (S : Finset X) (T : Finset E) (L : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hs : 0 < mass p S) (hh : mass p S ≤ 1/2) (hl : 0 < L)
    (hc : ∀ x y, (if separated S x y then (1:ℝ) else 0) ≤ ∑ e ∈ T, R x y e)
    (he : ∀ e f, o e = o f → load p R e = load p R f)
    (hb : ∀ e, (Fintype.card E:ℝ) * (∑ f ∈ orbit o e, load p R f) ≤
      L * (orbit o e).card) :
    (1 - mass p S) / L ≤ conductance p S T ∧ 1 / (2*L) ≤ conductance p S T := by
  have mpos : 0 < (Fintype.card E:ℝ) := by exact_mod_cast Fintype.card_pos
  have single : ∀ e, (Fintype.card E:ℝ) * load p R e ≤ L := by
    intro e
    have ne : 0 < ((orbit o e).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show (orbit o e).Nonempty from ⟨e, by simp [orbit]⟩)
    have same : (∑ f ∈ orbit o e, load p R f) =
        ((orbit o e).card:ℝ) * load p R e := by
      calc
        _ = ∑ _ ∈ orbit o e, load p R e :=
          sum_congr rfl fun f hf => he f e (mem_filter.mp hf).2
        _ = _ := by simp
    have h := hb e
    rw [same] at h
    apply le_of_mul_le_mul_right _ ne
    linarith
  have crossing : 2 * mass p S * (1 - mass p S) ≤ ∑ e ∈ T, load p R e := by
    rw [← boundary p hn S, total]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hc x y) (mul_nonneg (hp x) (hp y))
  have h : (Fintype.card E:ℝ) * (2 * mass p S * (1 - mass p S)) ≤ (T.card:ℝ) * L := by
    apply le_trans (mul_le_mul_of_nonneg_left crossing mpos.le)
    rw [mul_sum]
    simpa using sum_le_sum (s := T) (fun e _ => single e)
  have estimate : (1 - mass p S) / L ≤ conductance p S T := by
    unfold conductance
    rw [div_le_div_iff₀ hl (by positivity)]
    linarith
  refine ⟨estimate, le_trans ?_ estimate⟩
  rw [div_le_div_iff₀ (by positivity) hl]
  nlinarith

/-- Deduce the diameter bound from the least orbit share in `thm:share`. -/
theorem shareBound {X E I : Type} [Fintype X] [Fintype E] [Nonempty E]
    (p : X → ℝ) (R : X → X → E → ℝ) (o : E → I)
    (S : Finset X) (T : Finset E) (D a : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hs : 0 < mass p S) (hh : mass p S ≤ 1/2) (hd : 0 < D) (ha : 0 < a)
    (hc : ∀ x y, (if separated S x y then (1:ℝ) else 0) ≤ ∑ e ∈ T, R x y e)
    (hr : ∀ x y e, 0 ≤ R x y e) (hD : ∀ x y, ∑ e, R x y e ≤ D)
    (he : ∀ e f, o e = o f → ∃ σ : Equiv.Perm X, (∀ x, p (σ x) = p x) ∧
      ∀ x y, R (σ x) (σ y) f = R x y e)
    (hb : ∀ e, a * Fintype.card E ≤ (orbit o e).card) :
    a / (2*D) ≤ conductance p S T := by
  have equal : ∀ e f, o e = o f → load p R e = load p R f := by
    intro e f h
    obtain ⟨σ, hσ, hu⟩ := he e f h
    exact invariant p R e f σ hσ hu
  have tot : (∑ e, load p R e) ≤ D := by
    rw [total]
    calc
      _ ≤ ∑ x, ∑ y, p x * p y * D :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hD x y) (mul_nonneg (hp x) (hp y))
      _ = D := by simp only [← sum_mul, ← mul_sum, hn, one_mul]
  have bnd : ∀ e, (Fintype.card E:ℝ) * (∑ f ∈ orbit o e, load p R f) ≤
      D/a * (orbit o e).card := by
    intro e
    have nload : ∀ e, 0 ≤ load p R e :=
      fun f => sum_nonneg fun x _ => sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hp x) (hp y)) (hr x y f)
    have d := (sum_le_sum_of_subset_of_nonneg (f := load p R) (subset_univ (orbit o e))
      (fun f _ _ => nload f)).trans tot
    apply le_trans (mul_le_mul_of_nonneg_left d (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith [mul_le_mul_of_nonneg_left (hb e) hd.le]
  have b := (orbitBound p R o S T (D/a) hp hn hs hh (div_pos hd ha) hc equal bnd).2
  rw [show a / (2*D) = 1 / (2*(D/a)) by field_simp]
  exact b

end OrbitCuts
