module

public import TuranTriples.Results

@[expose] public section

namespace TuranTriples

open Finset

variable {V : Type} [Fintype V]

def cube (g : V → V → V → ℤ) : ℤ := ∑ x, ∑ y, ∑ z, g x y z

theorem cube_rotate (g : V → V → V → ℤ) :
    cube (fun x y z => g y z x) = cube g := by
  unfold cube
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem cube_sub (f g : V → V → V → ℤ) :
    cube (fun x y z => f x y z - g x y z) = cube f - cube g := by
  simp only [cube, sum_sub_distrib]

theorem cube_add (f g : V → V → V → ℤ) :
    cube (fun x y z => f x y z + g x y z) = cube f + cube g := by
  simp only [cube, sum_add_distrib]

theorem cube_triple (f g h : V → ℤ) :
    cube (fun x y z => f x * g y * h z) = (∑ x, f x) * (∑ x, g x) * (∑ x, h x) := by
  simp only [cube, ← mul_sum, ← sum_mul]

theorem cube_sum {I : Type} (s : Finset I) (h : I → V → V → V → ℤ) :
    cube (fun x y z => ∑ i ∈ s, h i x y z) = ∑ i ∈ s, cube (h i) := by
  unfold cube
  simp_rw [sum_comm (s := univ) (t := s)]

def flag (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

variable [DecidableEq V]

omit [Fintype V] in
theorem triple_card {x y z : V} :
    #({x,y,z} : Finset V) = 3 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  constructor
  · intro h
    by_cases h₁ : x = y
    · subst y
      rw [insert_idem] at h
      have := card_insert_le x ({z} : Finset V)
      rw [card_singleton] at this
      omega
    by_cases h₂ : x = z
    · subst z
      have hh : ({x,y,x} : Finset V) = {x,y} := by ext; simp; tauto
      rw [hh] at h
      have := card_insert_le x ({y} : Finset V)
      rw [card_singleton] at this
      omega
    by_cases h₃ : y = z
    · subst z
      rw [insert_eq_of_mem (mem_singleton_self y)] at h
      have := card_insert_le x ({y} : Finset V)
      rw [card_singleton] at this
      omega
    exact ⟨h₁,h₂,h₃⟩
  · exact fun ⟨h₁,h₂,h₃⟩ => card_eq_three.mpr ⟨x,y,z,h₁,h₂,h₃,rfl⟩

/-- A three-set has six ordered listings. -/
theorem cube_six {s : Finset V} (hs : #s = 3) :
    cube (fun x y z => flag ({x,y,z} = s)) = 6 := by
  have hh (x y z : V) : ({x,y,z} : Finset V) = s ↔
      x ∈ s ∧ y ∈ s.erase x ∧ z ∈ (s.erase x).erase y := by
    rw [mem_erase,mem_erase,mem_erase]
    constructor
    · rintro rfl
      obtain ⟨h₁,h₂,h₃⟩ := triple_card.mp hs
      simp [h₁.symm,h₂.symm,h₃.symm]
    · rintro ⟨hx,⟨hyx,hy⟩,hzy,hzx,hz⟩
      have hcard : #({x,y,z} : Finset V) = 3 := triple_card.mpr ⟨hyx.symm,hzx.symm,hzy.symm⟩
      exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr
        ⟨hy,singleton_subset_iff.mpr hz⟩⟩) (le_of_eq (hs.trans hcard.symm))
  unfold cube
  simp only [flag, hh, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have H (x : V) (hx : x ∈ s) :
      (∑ y ∈ s.erase x, ∑ _z ∈ (s.erase x).erase y, (1:ℤ)) = 2 := by
    have hE : #(s.erase x) = 2 := by rw [card_erase_of_mem hx, hs]
    calc
      _ = ∑ _y ∈ s.erase x, (1:ℤ) := by
        apply sum_congr rfl
        intro y hy
        rw [sum_const,card_erase_of_mem hy,hE]
        rfl
      _ = 2 := by rw [sum_const,hE]; norm_num
  rw [sum_eq_card_nsmul H, hs]
  norm_num


def mark (b : Bool) : ℤ := if b then 1 else 0

def ordered (g : Rule V) (x y z : V) : ℤ :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z then mark (g x y z) else 0

theorem ordered_card {n : ℕ} {X : Type} {e : Rule X} (he : Symm e) (f : Fin n → X) :
    cube (ordered (fun x y z => e (f x) (f y) (f z))) = 6 * #(sample e f) := by
  classical
  let E := sample e f
  have hm (x y z : Fin n) :
      ordered (fun x y z => e (f x) (f y) (f z)) x y z =
        ∑ s ∈ E, flag ({x,y,z} = s) := by
    simp only [flag, sum_ite_eq, E, sample, mem_filter, mem_powersetCard,
      subset_univ, true_and, triple_card, ordered, mark]
    by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z
    · rw [hit_iff he h.1 h.2.1 h.2.2]
      simp [h]
    · rw [ite_eq_right h, ite_eq_right (by tauto)]
  rw [show ordered (fun x y z => e (f x) (f y) (f z)) =
      fun x y z => ∑ s ∈ E, flag ({x,y,z} = s) from funext fun x => funext fun y =>
        funext fun z => hm x y z,
    cube_sum E (fun s x y z => flag ({x,y,z} = s))]
  have hE : ∀ s ∈ E, cube (fun x y z => flag ({x,y,z} = s)) = 6 :=
    fun _ hs => cube_six (mem_powersetCard.mp (mem_filter.mp hs).1).2
  rw [sum_eq_card_nsmul hE, nsmul_eq_mul, mul_comm]

omit [DecidableEq V] in
theorem cube_equiv {X : Type} [Fintype X] (e : X ≃ V) (g : V → V → V → ℤ) :
    cube (fun x y z => g (e x) (e y) (e z)) = cube g := by
  unfold cube
  exact Fintype.sum_equiv e _ _ fun _ =>
    Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl

end TuranTriples
