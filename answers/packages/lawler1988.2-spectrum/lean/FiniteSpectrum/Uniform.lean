module

public import FiniteSpectrum.Age

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

variable {d l : ℕ} {r : ℝ}

lemma uniformMass (hd : 0 < d) (l : ℕ) :
    (∑ x : Sites d l, uniform x) = 1 := by
  simp only [uniform,sum_const,card_univ,Sites,Fintype.card_sum,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add]
  field_simp

lemma uniformSum (f : Sites d l → ℝ) :
    avg uniform f = ((∑ i, f (.inl i)) + ∑ j, f (.inr j)) / ((d:ℝ)+l) := by
  rw [avg,Fintype.sum_sum_type]
  simp only [uniform,← mul_sum,← mul_add]
  rw [one_div,inv_mul_eq_div]

lemma clockShift (f : Sites d l → ℝ) :
    (∑ i, tick f (.inl i)) - (∑ i, f (.inl i)) = sink f - read f 0 := by
  have e : (∑ i, f (.inl i)) = ∑ i ∈ range d, read f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [read]
  rw [e]
  simp only [tick]
  rw [Fin.sum_univ_eq_sum_range (fun i => read f (i+1)),← sum_sub_distrib,
    sum_range_sub,show read f d = sink f by simp [read]]

lemma clockInv (hd : 0 < d) (hl : 0 < l) (f : Sites d l → ℝ) :
    avg uniform (clock f) = avg uniform f := by
  rw [clock,avg_step _ _ (uniformMass hd l),uniformSum,uniformSum,← mul_div_assoc,← add_div]
  have hr : ratio l * ((l:ℝ)+1) = l := by unfold ratio; field_simp
  have h₁ : ∑ j, tick f (.inr j) = (l:ℝ) * sink f := by simp [tick]
  have h₂ : ∑ j, f (.inr j) = (l:ℝ) * sink f := by unfold sink; field_simp
  rw [h₁,h₂]
  congr 1
  linarith only [congrArg (fun x => ratio l * x) (clockShift f),
    congrArg (fun x => x * sink f) hr]

/-- Check uniform stationarity by summing the transitions. `lem:uniform` -/
theorem clockStationary {d l : ℕ} (hd : 0 < d) (hl : 0 < l) :
    Stationary (clock (d := d) (l := l)) uniform := by
  have hr : 0 < ratio l := by unfold ratio; positivity
  have hu : 0 ≤ 1-ratio l := by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity : 0 < (l:ℝ)+1)).mpr (by linarith)
  refine kernel hl hr.le (by intro x; unfold uniform; positivity) (uniformMass hd l)
    ?_ ?_ ?_ ?_ (clockInv hd hl)
  · rw [read_const hl,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ratio]
    field_simp
    ring
  · intro f g h
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (read_le h _) hr.le)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) hu)
  · intro f g
    rw [read_add,sum_add_distrib]
    ring
  · intro a f
    rw [read_mul, ← mul_sum]
    ring

/-- Evaluate the initial block and its flow. `lem:flow` -/
theorem clockCut {d l : ℕ} (hd : 0 < d) (hl : 0 < l) :
    let g : Sites d l → ℝ := initial
    avg uniform g = (d : ℝ) / ((d : ℝ) + l) ∧
      energy clock uniform g g = ratio l / ((d : ℝ) + l) := by
  let g : Sites d l → ℝ := initial
  have hf : energy clock uniform g g =
      avg uniform (fun x => (1-g x) * clock g x) := by
    have ha := (clockStationary hd hl).inv g
    unfold avg at ha
    have h (x : Sites d l) : g x * (g x - clock g x) =
        g x - clock g x + (1 - g x) * clock g x := by
      cases x <;> simp [g,initial]
    unfold energy avg
    simp only [h, mul_add, sum_add_distrib]
    simp only [mul_sub, sum_sub_distrib] at *
    rw [ha, sub_self,zero_add]
  have hj (j : Fin l) : clock g (.inr j) = 1 / ((l : ℝ) + 1) := by
    simp [clock,step,g,initial,read,hd,tick,sink,ratio]
    field_simp
    ring
  constructor
  · rw [uniformSum]
    simp [initial]
  · rw [hf,uniformSum]
    simp [g] at hj
    simp [g,initial,hj,ratio,div_eq_mul_inv]

/-- Exhibit a uniform chain with small expansion and finite forgetting time. `thm:expansion` -/
theorem clockExpansion {d l : ℕ} (hd : 0 < d) (h₁ : d ≤ l) (h₂ : l ≤ d+1) :
    let g : Sites d l → ℝ := initial
    Stationary (clock (d := d) (l := l)) uniform ∧
      forgets (clock (d := d) (l := l)) d ∧ Binary g ∧
      0 < avg uniform g ∧ avg uniform g ≤ 1 / 2 ∧
      energy clock uniform g g ≤ 2 / ((d : ℝ) + l) * avg uniform g := by
  have hl := hd.trans_le h₁
  obtain ⟨hm,he⟩ := clockCut hd hl
  have ha : (d:ℝ) ≤ (l:ℝ) := by exact_mod_cast h₁
  have hb : (l:ℝ) ≤ d+1 := by exact_mod_cast h₂
  have hc : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨clockStationary hd hl,clockForgets hd hl _ _,?_,?_,?_,?_⟩
  · rintro (i|i) <;> simp [initial]
  · rw [hm]
    positivity
  · rw [hm]
    field_simp
    linarith
  · rw [hm,he,ratio]
    field_simp
    nlinarith

end FiniteSpectrum
