module

public import ReceiverTest.CubicMean

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {E S : Type} [Fintype E] [Fintype S]

structure Law (E S : Type) [Fintype S] where
  p : E → S → ℝ
  nonneg : ∀ e s, 0 ≤ p e s
  total : ∀ e, ∑ s, p e s = 1

open Function

def Omits (e : E) (f : (E → S) → ℝ) : Prop :=
  ∀ x s, f (update x e s) = f x

namespace Law

variable (L : Law E S)

def mass (x : E → S) : ℝ := ∏ e, L.p e (x e)

lemma mass_nonneg (x) : 0 ≤ L.mass x :=
  prod_nonneg fun _ _ => L.nonneg _ _

lemma mass_total : ∑ x, L.mass x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum L.p]
  simp [L.total]

def sweep (e : E) (f : (E → S) → ℝ) (x : E → S) : ℝ :=
  avg (L.p e) (fun s => f (update x e s))

lemma update_balance (e : E) (x : E → S) (s : S) :
    L.mass x * L.p e s = L.mass (update x e s) * L.p e (x e) := by
  let w := fun y : E → S => ∏ i ∈ univ.erase e, L.p i (y i)
  have h (y) : L.mass y = w y * L.p e (y e) :=
    (prod_erase_mul _ (fun i => L.p i (y i)) (mem_univ e)).symm
  have hu : w (update x e s) = w x := by
    apply prod_congr rfl
    intro i hi
    rw [update_of_ne (mem_erase.mp hi).1]
  rw [h,h,hu,update_self]
  ring

/-- Exchange a coordinate with an independent draw from its own law. -/
lemma sweep_avg (e : E) (f : (E → S) → ℝ) : avg L.mass (L.sweep e f) = avg L.mass f := by
  let T := fun z : (E → S) × S => (update z.1 e z.2,z.1 e)
  have ht : Involutive T := by
    intro z
    simp [T,update_eq_self]
  let g := fun z : (E → S) × S => L.mass z.1 * (L.p e z.2 * f z.1)
  have h : ∑ z, g (T z) = ∑ z, g z :=
    Fintype.sum_equiv (ht.toPerm T) _ _ fun _ => rfl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  calc
    _ = ∑ x : E → S, ∑ s, g (T (x,s)) := by
      simp only [avg,sweep,mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro s _
      simp only [g,T,← mul_assoc]
      rw [L.update_balance e x s]
    _ = ∑ x : E → S, ∑ s, g (x,s) := h
    _ = _ := by
      simp only [g,← mul_sum,← sum_mul,L.total,one_mul,avg]

lemma exchange (e : E) (f : (E → S) → S → ℝ)
    (ho : ∀ s, Omits e (fun x => f x s)) :
    avg L.mass (fun x => f x (x e)) = avg L.mass (fun x => avg (L.p e) (f x)) := by
  rw [← L.sweep_avg e (fun x => f x (x e))]
  apply avg_congr
  intro x
  unfold sweep
  apply avg_congr
  intro s
  simp only [update_self]
  exact ho s x s

lemma factor {e : E} {f : (E → S) → ℝ} (ho : Omits e f) (g : S → ℝ) :
    avg L.mass (fun x => f x * g (x e)) = avg L.mass f * avg (L.p e) g := by
  rw [L.exchange e (fun x s => f x * g s) (by
    intro s x t
    exact congrArg (· * g s) (ho x t))]
  simp only [avg_left,avg_right]

lemma marginal (e : E) (g : S → ℝ) :
    avg L.mass (fun x => g (x e)) = avg (L.p e) g := by
  rw [L.exchange e (fun _ s => g s) (fun _ _ _ => rfl)]
  exact avg_const L.mass_total _

omit [Fintype E] in
lemma sweep_omits (e : E) (f : (E → S) → ℝ) : Omits e (L.sweep e f) := by
  intro x s
  simp only [sweep,update_idem]

omit [Fintype E] in
lemma sweep_preserves (e : E) {d : E} {f : (E → S) → ℝ} (ho : Omits d f) :
    Omits d (L.sweep e f) := by
  by_cases he : d = e
  · subst d
    exact L.sweep_omits _ _
  intro x t
  unfold sweep
  apply avg_congr
  intro s
  rw [update_comm he,ho]

lemma sweep_contract (e : E) (f g : (E → S) → ℝ) :
    avg L.mass (fun x => (L.sweep e f x - L.sweep e g x)^2) ≤
      avg L.mass (fun x => (f x-g x)^2) := by
  rw [← L.sweep_avg e (fun x => (f x-g x)^2)]
  apply avg_mono L.mass_nonneg
  intro x
  unfold sweep
  rw [← avg_sub]
  exact avg_sq (L.nonneg _) (L.total _) _

lemma sweep_residual (e : E) (f : (E → S) → ℝ) {g : (E → S) → ℝ} (hg : Omits e g) :
    avg L.mass (fun x => f x ^ 2) ≤ avg L.mass (fun x => L.sweep e f x ^ 2) +
      avg L.mass (fun x => (f x-g x)^2) := by
  rw [← sub_le_iff_le_add,← avg_sub,← L.sweep_avg e (fun x => f x^2 - (f x-g x)^2)]
  apply avg_mono L.mass_nonneg
  intro x
  unfold sweep
  have h (t : S) : f (update x e t)^2 - (f (update x e t)-g (update x e t))^2 =
      2*g x*f (update x e t) - g x^2 := by rw [hg];ring
  simp only [h,avg_sub,avg_left,avg_const (L.total e)]
  nlinarith [sq_nonneg (g x-avg (L.p e) (fun t => f (update x e t)))]

end Law

end

end ReceiverTest.Cubic
