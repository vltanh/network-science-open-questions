module

public import Pendant.Incidence

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

lemma siteMean_mul (r : ℕ) (f : Finset V → ℝ) (hn : r < Fintype.card V) (i : V) :
    siteTotal r f i = siteCount V r * siteMean r f i :=
  (mul_div_cancel₀ _ (siteCount_pos r hn).ne').symm

lemma siteMean_sum (r : ℕ) (f : Finset V → ℝ) (hf : ∑ A ∈ layer V r, f A = 0) :
    ∑ i, siteMean r f i = 0 := by
  simp only [siteMean,← sum_div,total_sum,hf,mul_zero,zero_div]

lemma linear_change (r : ℕ) (f : Finset V → ℝ) {i j : V} {A : Finset V}
    (hi : i ∈ A) (hj : j ∉ A) :
    linearPart r f A - linearPart r f (insert j (A.erase i)) =
      (siteMean r f i - siteMean r f j) / projectionScale V r := by
  have h := sum_insert (f := siteMean r f) (notMem_erase i A)
  rw [insert_erase hi] at h
  have hj' : j ∉ A.erase i := fun p => hj (mem_of_mem_erase p)
  rw [linearPart,linearPart, h,sum_insert hj',← sub_div,add_sub_add_right_eq_sub]

lemma linear_centered (r : ℕ) (f : Finset V → ℝ) (hr : 0 < r)
    (hf : ∑ A ∈ layer V r, f A = 0) : ∑ A ∈ layer V r, linearPart r f A = 0 := by
  have h := site_sum r (fun _ => 1) (siteMean r f)
  simp only [siteTotal,sum_const,nsmul_eq_mul,mul_one,site_card r hr,← sum_mul,
    siteMean_sum r f hf,zero_mul] at h
  simp only [linearPart,← sum_div,← h,zero_div]

lemma linear_fibers (r : ℕ) (f : Finset V → ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hf : ∑ A ∈ layer V r, f A = 0) :
    ∀ i, siteTotal r (fun A => f A - linearPart r f A) i = 0 := by
  let R := fun A => f A - linearPart r f A
  have hd (i j : V) : siteTotal r R i = siteTotal r R j := by
    by_cases hij : i = j
    · rw [hij]
    have ha : siteTotal r (linearPart r f) i - siteTotal r (linearPart r f) j =
        siteTotal r f i - siteTotal r f j := by
      rw [site_difference]
      have hs : ∀ A ∈ (layer V r).filter (fun A => i ∈ A ∧ j ∉ A),
          linearPart r f A - linearPart r f (insert j (A.erase i)) =
          (siteMean r f i - siteMean r f j) / projectionScale V r := by
        intro A hA
        exact linear_change _ _ (mem_filter.mp hA).2.1 (mem_filter.mp hA).2.2
      rw [sum_congr rfl hs, sum_const,nsmul_eq_mul,moving_card _ hr hn i j hij,
        siteMean_mul r f hn i,siteMean_mul r f hn j]
      have hp := scale_pos r hr hn
      field_simp
    simp only [R,siteTotal,sum_sub_distrib] at ha ⊢
    linarith only [ha]
  have hz : ∑ i, siteTotal r R i = 0 := by
    simp only [total_sum,R,sum_sub_distrib,hf,linear_centered r f hr hf,sub_self,mul_zero]
  intro i
  rw [sum_congr (g := fun _ => siteTotal r R i) rfl (fun j _ => hd j i),sum_const,
    card_univ,nsmul_eq_mul] at hz
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Nat.zero_lt_of_lt hn
  exact (mul_eq_zero.mp hz).resolve_left hp.ne'

lemma linear_pairing (r : ℕ) (f g : Finset V → ℝ) :
    (∑ A ∈ layer V r, linearPart r f A * g A) =
      (∑ i, siteMean r f i * siteTotal r g i) / projectionScale V r := by
  simp only [linearPart,div_mul_eq_mul_div,← sum_div,site_sum]

lemma linear_norms (r : ℕ) (f R : Finset V → ℝ) (hn : r < Fintype.card V)
    (hr : ∀ i, siteTotal r R i = 0) (he : ∀ A, R A = f A - linearPart r f A) :
    (∑ A ∈ layer V r, f A ^ 2) = (∑ A ∈ layer V r, linearPart r f A ^ 2) +
      ∑ A ∈ layer V r, R A ^ 2 ∧
    (∑ A ∈ layer V r, linearPart r f A ^ 2) =
      siteCount V r / projectionScale V r * ∑ i, siteMean r f i ^ 2 := by
  have hz : ∑ A ∈ layer V r, linearPart r f A * R A = 0 := by
    simp only [linear_pairing,hr,mul_zero,sum_const_zero,zero_div]
  constructor
  · calc
      _ = (∑ A ∈ layer V r, linearPart r f A ^ 2) +
          (∑ A ∈ layer V r, R A ^ 2) + 2*(∑ A ∈ layer V r, linearPart r f A * R A) := by
        rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
        exact sum_congr rfl fun A _ => by rw [he]; ring
      _ = _ := by rw [hz,mul_zero,add_zero]
  · calc
      _ = (∑ A ∈ layer V r, linearPart r f A * f A) -
          ∑ A ∈ layer V r, linearPart r f A * R A := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun A _ => by rw [he]; ring
      _ = _ := by
        rw [hz,sub_zero,linear_pairing,div_mul_eq_mul_div,mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => by rw [siteMean_mul r f hn i]; ring

lemma linear_move (r : ℕ) (f R : Finset V → ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hz : ∀ i, siteTotal r R i = 0) (he : ∀ A, R A = f A - linearPart r f A)
    (i j : V) (hij : i ≠ j) :
    moveEnergy r f i j = moveEnergy r (linearPart r f) i j + moveEnergy r R i j ∧
    moveEnergy r (linearPart r f) i j =
      siteCount V r / projectionScale V r * (siteMean r f i - siteMean r f j)^2 := by
  let S := (layer V r).filter (fun A => i ∈ A ∧ j ∉ A)
  let x := (siteMean r f i - siteMean r f j) / projectionScale V r
  have hd (A : Finset V) (ha : A ∈ S) :
      linearPart r f A - linearPart r f (insert j (A.erase i)) = x :=
    linear_change _ _ (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
  have hm : ∑ A ∈ S, (R A - R (insert j (A.erase i))) = 0 := by
    rw [← site_difference,hz,hz,sub_self]
  constructor
  · calc
      _ = moveEnergy r (linearPart r f) i j + moveEnergy r R i j +
          2*x * ∑ A ∈ S, (R A - R (insert j (A.erase i))) := by
        unfold moveEnergy
        rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro A ha
        rw [← hd A ha,he,he]
        ring
      _ = _ := by rw [hm,mul_zero,add_zero]
  · have hp := scale_pos r hr hn
    calc
      _ = ∑ _ ∈ S, x^2 := sum_congr rfl fun A ha => by rw [hd A ha]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,moving_card r hr hn i j hij]
        unfold x
        field_simp

lemma constants_orthogonal {X : Type} (S : Finset X) (f : X → ℝ)
    (h : ∑ x ∈ S, f x = 0) (z : ℝ) :
    (∑ x ∈ S, (f x-z)^2) = (∑ x ∈ S, f x^2) + (S.card : ℝ)*z^2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,h,
    mul_zero,zero_mul,sub_zero,sum_const,nsmul_eq_mul]

end Pendant
