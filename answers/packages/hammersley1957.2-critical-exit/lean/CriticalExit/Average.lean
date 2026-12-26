module

public import CriticalExit.Explore
public import CriticalExit.Coins

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {I : Type*} {s : Finset I} {p q : ℝ}

lemma avg_mono (hp : p ∈ Set.Icc (0 : ℝ) 1) {f g : Finset I → ℝ}
    (h : ∀ o ⊆ s, f o ≤ g o) : avg p s f ≤ avg p s g := by
  refine sum_le_sum fun o ho => mul_le_mul_of_nonneg_left (h o (mem_powerset.mp ho)) ?_
  refine prod_nonneg fun i _ => ?_
  split
  · exact hp.1
  · exact sub_nonneg.mpr hp.2

lemma avg_congr {f g : Finset I → ℝ} (h : ∀ o ⊆ s, f o = g o) : avg p s f = avg p s g :=
  sum_congr rfl fun o ho => congrArg _ (h o (mem_powerset.mp ho))

lemma avg_const (p t : ℝ) (s : Finset I) : avg p s (fun _ => t) = t := by
  have h : ∑ o ∈ s.powerset, mass p s o = 1 := by simpa [prob] using prob_full p s
  rw [avg, ← sum_mul, h, one_mul]

lemma avg_mul (p c : ℝ) (s : Finset I) (f : Finset I → ℝ) :
    avg p s (fun o => c * f o) = c * avg p s f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma avg_add (p : ℝ) (s : Finset I) (f g : Finset I → ℝ) :
    avg p s (fun o => f o + g o) = avg p s f + avg p s g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_prob (p : ℝ) (s : Finset I) (A : Finset I → Prop) :
    avg p s (fun o => if A o then 1 else 0) = prob p s A := by
  simp [avg,prob,mul_ite]

lemma avg_insert {i : I} (hi : i ∉ s) (f : Finset I → ℝ) :
    avg p (insert i s) f = (1-p) * avg p s f + p * avg p s (fun o => f (insert i o)) := by
  unfold avg
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun o ho => ?_
    have no := notMem_mono (mem_powerset.mp ho) hi
    simp [mass, prod_insert hi, no, mul_assoc]
  · refine sum_congr rfl fun o _ => ?_
    have hm : mass p (insert i s) (insert i o) = p * mass p s o := by
      simp only [mass, prod_insert hi, mem_insert, true_or, ↓reduceIte]
      congr 1
      exact prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
    simp [hm, mul_assoc]

lemma splice_first {D a b : Finset I} {i : I} (h : i ∈ D) :
    i ∈ splice D a b ↔ i ∈ a := by simp [splice,h]

lemma splice_second {D a b : Finset I} {i : I} (h : i ∉ D) :
    i ∈ splice D a b ↔ i ∈ b := by simp [splice,h]

lemma splice_sub {D a b : Finset I} (ha : a ⊆ s) (hb : b ⊆ s) :
    splice D a b ⊆ s := by
  intro i hi
  by_cases h : i ∈ D
  · exact ha ((splice_first h).mp hi)
  · exact hb ((splice_second h).mp hi)

lemma splice_twice (D a b : Finset I) : splice D (splice D a b) (splice D b a) = a := by
  ext i
  by_cases h : i ∈ D <;> simp [splice,h]

lemma splice_mass (D a b : Finset I) :
    mass p s (splice D a b) * mass p s (splice D b a) = mass p s a * mass p s b := by
  unfold mass
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ D <;> simp [splice,h,mul_comm]

/-- Refresh the unexamined coordinates when the examined set is determined
by its own values. The swap is a measure-preserving involution. -/
theorem refresh (p : ℝ) (s : Finset I) (D : Finset I → Finset I)
    (stable : ∀ a ⊆ s, ∀ b ⊆ s, D (splice (D a) a b) = D a) (f : Finset I → ℝ) :
    avg p s f = avg p s (fun a => avg p s (fun b => f (splice (D a) a b))) := by
  let P := s.powerset ×ˢ s.powerset
  let flip := fun z : Finset I × Finset I =>
    (splice (D z.1) z.1 z.2, splice (D z.1) z.2 z.1)
  have valid : ∀ z ∈ P, flip z ∈ P := by
    rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_powerset.mpr (splice_sub (mem_powerset.mp ha) (mem_powerset.mp hb)),
      mem_powerset.mpr (splice_sub (mem_powerset.mp hb) (mem_powerset.mp ha))⟩
  have invol : ∀ z ∈ P, flip (flip z) = z := by
    rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    simp only [flip,stable _ (mem_powerset.mp ha) _ (mem_powerset.mp hb),splice_twice]
  have av (g : Finset I → Finset I → ℝ) :
      avg p s (fun a => avg p s (fun b => g a b)) =
        ∑ z ∈ P, (mass p s z.1 * mass p s z.2) * g z.1 z.2 := by
    simp only [avg, P, sum_product, mul_sum, mul_assoc]
  have he : avg p s f = avg p s (fun a => avg p s (fun _ => f a)) := by simp [avg_const]
  rw [he,av,av]
  symm
  refine sum_nbij' flip flip valid valid invol invol ?_
  rintro ⟨a,b⟩ _
  simp only [flip,splice_mass]

end CriticalExit
