module

public import ReceiverTest.CubicShift
public import ReceiverTest.CubicVariance

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {E S : Type} [Fintype E] [Fintype S]

def part (g : E → S → ℝ) (A : Finset E) (x : E → S) : ℝ :=
  ∑ e ∈ A, g e (x e)

omit [Fintype E] [Fintype S] in
lemma part_omits {A : Finset E} {e : E} (g : E → S → ℝ) (h : e ∉ A) :
    Omits e (part g A) := by
  intro x s
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (show i ≠ e by rintro rfl;exact h hi)]

omit [Fintype E] [Fintype S] in
lemma part_insert {A : Finset E} {e : E} (g : E → S → ℝ) (h : e ∉ A) :
    part g (insert e A) = fun x => part g A x + g e (x e) := by
  funext x
  rw [part,sum_insert h,add_comm,part]

namespace Law

variable (L : Law E S)

lemma step {e : E} {f : (E → S) → ℝ} {u : S → ℝ} (ho : Omits e f)
    (hf : avg L.mass f = 0) (hu : avg (L.p e) u = 0) :
    let g := fun x => f x + u (x e)
    avg L.mass g = 0 ∧
    avg L.mass (fun x => g x ^ 2) = avg L.mass (fun x => f x ^ 2) +
      avg (L.p e) (fun s => u s ^ 2) ∧
    avg L.mass (fun x => g x ^ 3) = avg L.mass (fun x => f x ^ 3) +
      avg (L.p e) (fun s => u s ^ 3) ∧
    avg L.mass (fun x => g x ^ 4) = avg L.mass (fun x => f x ^ 4) +
      6 * avg L.mass (fun x => f x ^ 2) * avg (L.p e) (fun s => u s ^ 2) +
      avg (L.p e) (fun s => u s ^ 4) := by
  have h (d : ℕ) :
      avg L.mass (fun x => (f x + u (x e))^d) =
        avg L.mass (fun x => avg (L.p e) (fun s => (f x + u s)^d)) := by
    apply L.exchange e (fun x s => (f x + u s)^d)
    intro s x t
    simp only [ho x t]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [avg_add,hf,L.marginal e u,hu,add_zero]
  · simp only [h 2,shift₂ (L.total e) hu,avg_add,avg_const L.mass_total]
  · simp only [h 3,shift₃ (L.total e) hu,avg_add,avg_const L.mass_total,avg_right,avg_left,
      hf,mul_zero,zero_mul,add_zero]
  simp only [h 4,shift₄ (L.total e) hu,avg_add,avg_const L.mass_total,avg_right,avg_left,
    hf,mul_zero,zero_mul,add_zero]

def varianceSum (g : E → S → ℝ) (A : Finset E) : ℝ :=
  ∑ e ∈ A, avg (L.p e) (fun s => g e s ^ 2)

lemma moments {g : E → S → ℝ} {a : ℝ} (hc : ∀ e, avg (L.p e) (g e) = 0)
    (hb : ∀ e s, |g e s| ≤ a) (A : Finset E) :
    let v := L.varianceSum g A
    let f := part g A
    avg L.mass f = 0 ∧
    avg L.mass (fun x => f x ^ 2) = v ∧
    |avg L.mass (fun x => f x ^ 3)| ≤ a*v ∧
    avg L.mass (fun x => f x ^ 4) ≤ a^2*v + 3*v^2 := by
  induction A using Finset.induction_on with
  | empty => simp [varianceSum,part,avg]
  | @insert e A he ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    obtain ⟨hzero,htwo,hthree,hfour⟩ := L.step (part_omits g he) h₁ (hc e)
    have hV : L.varianceSum g (insert e A) =
        L.varianceSum g A + avg (L.p e) (fun s => g e s ^ 2) := by
      simp only [varianceSum,sum_insert he,add_comm]
    dsimp only
    rw [part_insert g he,hV]
    refine ⟨hzero,?_,?_,?_⟩
    · rw [htwo,h₂]
    · rw [hthree,mul_add]
      exact (abs_add_le _ _).trans (add_le_add h₃ (abs_cube_bound (L.nonneg e) (hb e)))
    rw [hfour,h₂]
    have h := fourth_bound (L.nonneg e) (hb e)
    nlinarith [sq_nonneg (avg (L.p e) (fun s => g e s ^ 2))]

end Law

end

end ReceiverTest.Cubic
