module

public import StopRoutes.Stops

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StopRoutes

lemma minIdentity (a b : ℝ) :
    -(min a b) = (|a - b| - a - b) / 2 := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Pair cost and Green rows, `thm:pair`. -/
theorem pairLaw {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (h : Kernel p P Z) (hg : Starts p P Point Z) (x y : X) :
    IsLeast {t | Feasible P (fun b : Bool => Point (if b then x else y)) t} (halfDist Z x y) := by
  let g := fun b : Bool => Z (if b then x else y)
  let w := fun z => -min (Z x z) (Z y z)
  have env : Envelope g w := by
    constructor
    · intro b z
      cases b
      · exact sub_nonneg.mpr (min_le_right _ _)
      · exact sub_nonneg.mpr (min_le_left _ _)
    · intro z
      rcases le_total (Z x z) (Z y z) with h|h
      · exact ⟨true, by simp [w, g, min_eq_left h]⟩
      · exact ⟨false, by simp [w, g, min_eq_right h]⟩
  have b := commonLaw p P Z (fun b : Bool => Point (if b then x else y)) g w h
    ⟨fun _ => hg.prob _, fun _ => hg.center _, fun _ => hg.solve _⟩ env
  have e : (∑ z, w z) = halfDist Z x y := by
    simp only [w, minIdentity, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, hg.center, sub_zero, halfDist]
  rwa [e] at b

/-- Stationary stopping costs and the reset average, `thm:reset`. -/
theorem resetLaw {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (a : X → ℝ) (h : Kernel p P Z) (hg : Starts p P Point Z)
    (hr : ∀ i z, p i * Z i z = p z * Z z i)
    (ha : ∀ i z, 0 ≤ Z i z + a i * p z) (he : ∀ i, ∃ z, Z i z + a i * p z = 0) :
    (∀ i, IsLeast {t | ∃ v, Exit P (Point i) p v ∧ ∑ z, v z = t} (a i)) ∧
    IsLeast {t | Feasible P Point t} (∑ i, p i * a i) ∧
    ∀ x y, halfDist Z x y ≤ ∑ i, p i * a i := by
  have env : Envelope Z (fun z => p z * a z) := by
    constructor
    · intro i z
      apply nonneg_of_mul_nonneg_right _ (h.pos i)
      rw [mul_add, hr]
      nlinarith [mul_nonneg (h.prob.1 z) (ha z i)]
    · intro z
      obtain ⟨i, hi⟩ := he z
      refine ⟨i, (mul_right_inj' (h.pos i).ne').mp ?_⟩
      rw [mul_add, hr, mul_zero]
      linarith [congrArg (fun u => p z * u) hi]
  have b := commonLaw p P Z Point Z _ h hg env
  refine ⟨fun i => ?_, b, fun x y => ?_⟩
  · constructor
    · let w := fun z => a i * p z
      have eq : (fun z => p z - w z + advance P w z) = p := by
        funext z
        have e : advance P w z = w z := by
          simp only [w, advance, mul_assoc, ← mul_sum]
          exact congrArg (a i * ·) (h.stat z)
        rw [e, sub_add_cancel]
      have e := shift (hg.solve i) w (ha i)
      rw [eq] at e
      exact ⟨_, e, by simp only [w, sum_add_distrib, hg.center, ← mul_sum, h.prob.2,
        mul_one, zero_add]⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨z, hz⟩ := he i
      have eq := identityRow h hv (hg.center i) (hg.solve i) z
      simp only [sub_self, zero_mul, sum_const_zero, add_zero] at eq
      apply (mul_le_mul_iff_left₀ (h.pos z)).mp
      linarith [hv.1 z]
  · obtain ⟨μ, hm, hex⟩ := b.1
    exact (pairLaw p P Z h hg x y).2 ⟨μ, hm, fun _ => hex _⟩

/-- A bound from coupled occupation counts, `thm:coupled`. -/
theorem coupled {X : Type} [Fintype X] (Z C : X → X → ℝ) (x y : X)
    (hc : ∀ i j, 0 ≤ C i j)
    (he : ∀ i, Z x i - Z y i = (∑ j, C i j) - ∑ j, C j i) :
    halfDist Z x y ≤ ∑ i, ∑ j, C i j := by
  have bound : ∀ i, |Z x i - Z y i| ≤ (∑ j, C i j) + ∑ j, C j i := by
    intro i
    rw [he i, abs_le]
    have a := sum_nonneg (s := univ) (fun j _ => hc i j)
    have b := sum_nonneg (s := univ) (fun j _ => hc j i)
    constructor <;> linarith
  have e := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_add_distrib, sum_comm (f := fun i j => C j i)] at e
  unfold halfDist
  linarith

lemma positiveMass {X : Type} [Fintype X] (Z : X → X → ℝ)
    (hc : ∀ x, ∑ i, Z x i = 0) (x y : X) :
    (∑ i, max (Z x i - Z y i) 0) = halfDist Z x y := by
  have a (r : ℝ) : max r 0 = (|r| + r) / 2 := by
    rcases le_total r 0 with h|h
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
  simp only [a, div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_sub_distrib, hc, sub_self, add_zero, halfDist]

/-- The oscillation bound on an eigenfunction, `thm:osc`. -/
theorem oscillation {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (f : X → ℝ) (x y : X) (t : ℝ) (hg : Starts p P Point Z)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hx : f x = 1) (hy : f y = 0)
    (ht : ∀ i, t * (f i - ∑ j, P i j * f j) = f i - ∑ j, p j * f j) :
    t ≤ halfDist Z x y := by
  have id (u : X) :
      (∑ i, Z u i * f i) = t * (f u - ∑ i, p i * f i) := by
    calc
      _ = ∑ i, Z u i * (t * (f i - ∑ j, P i j * f j)) := by
        simp only [ht, mul_sub, sum_sub_distrib, ← sum_mul, hg.center, zero_mul, sub_zero]
      _ = t * (∑ i, Z u i * (f i - ∑ j, P i j * f j)) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [← dual]
        simp [hg.solve, sub_mul, sum_sub_distrib, Point]
  rw [← positiveMass Z hg.center]
  have b : t = ∑ i, (Z x i - Z y i) * f i := by
    simp only [sub_mul, sum_sub_distrib, id, hx, hy]
    ring
  rw [b]
  refine sum_le_sum fun i _ => ?_
  rcases le_total (Z x i - Z y i) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (hf i).1).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_right h (hf i).2).trans (le_max_left _ _)

end StopRoutes
