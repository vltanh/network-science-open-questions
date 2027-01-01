module

public import Pendant.Octopus
public import Pendant.Incidence

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

lemma remaining_ne (x : V) (i : remaining x) : (i:V) ≠ x := (mem_erase.mp i.property).1

lemma remaining_size (x : V) : Fintype.card (remaining x) < Fintype.card V := by
  rw [Fintype.card_coe]
  exact card_lt_univ_of_notMem (notMem_erase x univ)

lemma sum_parts (x : V) (g : V → ℝ) :
    (∑ i, g i) = g x + (∑ i : remaining x, g i) := by
  unfold remaining
  rw [← add_sum_erase univ g (mem_univ x),← sum_attach (univ.erase x) g,attach_eq_univ]

lemma reduced_nonneg (w : V → V → ℝ) (x : V) (hw : ∀ i j, 0 ≤ w i j) (i j : remaining x) :
    0 ≤ reducedRates w x i j :=
  add_nonneg (hw i j) (div_nonneg (mul_nonneg (hw x i) (hw x j))
    (sum_nonneg fun k _ => hw x k))

lemma reduced_symm (w : V → V → ℝ) (x : V) (hs : ∀ i j, w i j = w j i) (i j : remaining x) :
    reducedRates w x i j = reducedRates w x j i := by
  rw [reducedRates,reducedRates,hs i j,mul_comm]

private lemma rate_parts (w F : V → V → ℝ) (x : V) (hs : ∀ i j, w i j = w j i)
    (hF : ∀ i j, F i j = F j i) (hz : F x x = 0) :
    rateEnergy w F =
      rateEnergy (fun i j : remaining x => w i j) (fun i j => F i j) +
        ∑ i : remaining x, w x i * F x i := by
  have h (i : remaining x) : (∑ j, w i j * F i j) =
      w x i * F x i + ∑ j : remaining x, w i j * F i j := by
    rw [sum_parts x,hs i x,hF i x]
  unfold rateEnergy
  rw [sum_parts x,sum_parts x (fun j => w x j * F x j),hz,mul_zero]
  simp only [h,sum_add_distrib]
  ring

private lemma rate_reduced (w : V → V → ℝ) (x : V) (F : remaining x → remaining x → ℝ) :
    rateEnergy (reducedRates w x) F =
      rateEnergy (fun i j : remaining x => w i j) F +
        ((∑ i : remaining x, ∑ j : remaining x, w x i * w x j * F i j)/2) /
          (∑ i : remaining x, w x i) := by
  simp only [rateEnergy,reducedRates,add_mul,sum_add_distrib,div_mul_eq_mul_div,← sum_div]
  ring

omit [DecidableEq V] in
private lemma weighted_pair (a g : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ c : ℝ, ((∑ i, ∑ j, a i*a j*(g i-g j)^2)/2)/(∑ i, a i) =
      ∑ i, a i*(g i-c)^2 := by
  by_cases hz : (∑ i, a i) = 0
  · refine ⟨0,?_⟩
    have h (i : V) : a i = 0 := (sum_eq_zero_iff_of_nonneg
      (fun i _ => ha i)).mp hz i (mem_univ _)
    simp [h]
  let c := (∑ i, a i*g i) / ∑ i, a i
  refine ⟨c,?_⟩
  have hc : (∑ i, a i * (g i - c)) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hz).symm
  have he (i j : V) : a i*a j*(g i-g j)^2 =
      (a i*(g i-c)^2)*a j + a i*(a j*(g j-c)^2) -
      2*(a i*(g i-c))*(a j*(g j-c)) := by ring
  apply (div_eq_iff hz).mpr
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hc,mul_zero,
    sub_zero]
  ring

lemma reduced_walk (w : V → V → ℝ) (x : V) (hw : ∀ i j, 0 ≤ w i j)
    (hsym : ∀ i j, w i j = w j i) (γ : ℝ) (hγ : 0 ≤ γ)
    (hwalk : Controls vertexCounting (weightedVertex w) γ) :
    Controls vertexCounting (weightedVertex (reducedRates w x)) γ := by
  intro g
  obtain ⟨c,hc⟩ := weighted_pair (fun i : remaining x => w x i) g (fun i => hw x i)
  let u (i : V) := if h : i ∈ remaining x then g ⟨i,h⟩ else c
  have h₁ : u x = c := dite_eq_right (notMem_erase x univ)
  have h₂ (i : remaining x) : u i = g i := dite_eq_left i.property
  have he : weightedVertex w u = weightedVertex (reducedRates w x) g := by
    rw [weightedVertex,weightedVertex,rate_parts w (fun i j => (u i-u j)^2) x hsym
      (fun _ _ => by ring) (by simp),rate_reduced]
    simp only [h₁,h₂,hc]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)
  obtain ⟨z,hz⟩ := hwalk u
  rw [he,vertexCounting,sum_parts x] at hz
  simp only [h₂] at hz
  exact ⟨z,(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hγ).trans hz⟩

private lemma star_bound (w : V → V → ℝ) (x : V) (r : ℕ) (f : Finset V → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    ((∑ i : remaining x, ∑ j : remaining x, w x i * w x j * moveEnergy r f i j)/2) /
      (∑ i : remaining x, w x i) ≤ ∑ i : remaining x, w x i * moveEnergy r f x i := by
  have hd : 0 ≤ ∑ i : remaining x, w x i := sum_nonneg fun i _ => hw x i
  rcases hd.eq_or_lt with hz | hp
  · rw [← hz,div_zero]
    exact sum_nonneg fun i _ => mul_nonneg (hw x i) (sum_nonneg fun _ _ => sq_nonneg _)
  let a := fun i => if i = x then 0 else w x i
  have ha : ∀ i, 0 ≤ a i := fun i => by unfold a; split; exact le_rfl; exact hw x i
  have hx : a x = 0 := ite_eq_left rfl
  have ho (i : remaining x) : a i = w x i := ite_eq_right (remaining_ne x i)
  have hsum : (∑ i, a i) = ∑ i : remaining x, w x i := by
    rw [sum_parts x,hx,zero_add]
    simp only [ho]
  have hs := octopus r x a f ha hx (hsum.symm ▸ hp)
  have hrow (i : V) : (∑ j, a i*a j*moveEnergy r f i j) =
      ∑ j : remaining x, a i*w x j*moveEnergy r f i j := by
    rw [sum_parts x,hx,mul_zero,zero_mul,zero_add]
    simp only [ho]
  rw [hsum,sum_parts x,sum_parts x (fun i => a i*moveEnergy r f x i)] at hs
  simp only [hrow] at hs
  simp only [hx,zero_mul,sum_const_zero,zero_add,ho] at hs
  apply (div_le_iff₀ hp).mpr
  linarith only [hs]

lemma reduced_slice (w : V → V → ℝ) (x : V) (r : ℕ) (f : Finset V → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i) :
    rateEnergy (reducedRates w x) (fun i j => moveEnergy r f i j) ≤
      weightedExclusion w r f := by
  rw [weightedExclusion,rate_parts w _ x hsym (moveEnergy_symm r f)
    (moveEnergy_self r f x),rate_reduced]
  exact add_le_add_right (star_bound w x r f hw) _


end Pendant
