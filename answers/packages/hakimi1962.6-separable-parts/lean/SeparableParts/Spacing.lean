module

public import SeparableParts.Partition

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts



/-- An even multiple of every positive difference of offsets. -/
def scale (s : Multiset ℕ) : ℕ :=
  2 * (s.map (fun x => (s.map (fun y => max 1 (x-y))).prod)).prod

def base (s : Multiset ℕ) (R : ℕ) : ℕ :=
  1 + scale s * (R*s.sum+s.sum+s.card+4)

def spread (s : Multiset ℕ) (R : ℕ) : Multiset ℕ :=
  s.map (raiseBy (base s R) (scale s))

def encoding (xs : List ℕ) (R : ℕ) : Multiset ℕ :=
  spread (tags (xs.sum+1) xs) R

variable {s : Multiset ℕ} {x y R A C : ℕ}

theorem product_positive (h : Positive s) : 0 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [prod_cons]
    rw [positive_cons] at h
    exact Nat.mul_pos h.1 (ih h.2)

theorem scale_pos (s : Multiset ℕ) : 0 < scale s := by
  apply Nat.mul_pos (by decide : 0 < 2)
  apply product_positive
  intro u hu
  obtain ⟨x,_,rfl⟩ := mem_map.mp hu
  apply product_positive
  intro v hv
  obtain ⟨y,_,rfl⟩ := mem_map.mp hv
  omega

theorem scale_dvd (hx : x ∈ s) (hy : y ∈ s) (hlt : x < y) :
    y-x ∣ scale s := by
  apply dvd_mul_of_dvd_right _ 2
  refine dvd_trans (b:=(s.map (fun z => max 1 (y-z))).prod) ?_
    (dvd_prod (mem_map.mpr ⟨y,hy,rfl⟩))
  exact dvd_prod (mem_map.mpr ⟨x,hx,max_eq_right (by omega)⟩)

theorem spread_coprime_aux (hd : y-x ∣ C) (hC : C ∣ A-1) (hA : 1 ≤ A) :
    (raiseBy A C x).Coprime (raiseBy A C y) := by
  let d := Nat.gcd (raiseBy A C x) (raiseBy A C y)
  have hx : d ∣ A+C*x := Nat.gcd_dvd_left _ _
  have hy : d ∣ A+C*y := Nat.gcd_dvd_right _ _
  have hp : d.Coprime C := by
    let g := d.gcd C
    have hgd : g ∣ d := Nat.gcd_dvd_left _ _
    have hgc : g ∣ C := Nat.gcd_dvd_right _ _
    have hg := Nat.dvd_sub ((Nat.dvd_add_left (dvd_mul_of_dvd_left hgc x)).mp
      (dvd_trans hgd hx)) (dvd_trans hgc hC)
    rw [show A-(A-1)=1 by omega] at hg
    exact Nat.dvd_one.mp hg
  have hg := Nat.dvd_sub hy hx
  rw [Nat.add_sub_add_left,← Nat.mul_sub] at hg
  exact hp.eq_one_of_dvd (dvd_trans (hp.dvd_of_dvd_mul_left hg) hd)

theorem spread_coprime (hx : x ∈ spread s R) (hy : y ∈ spread s R) (hne : x ≠ y) :
    x.Coprime y := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  have hA : scale s ∣ base s R-1 := by simp [base]
  have ha : 1 ≤ base s R := by unfold base; omega
  rcases lt_trichotomy u v with h | h | h
  · exact spread_coprime_aux (scale_dvd hu hv h) hA ha
  · exact (hne (by rw [h])).elim
  exact (spread_coprime_aux (scale_dvd hv hu h) hA ha).symm

theorem spread_odd (hx : x ∈ spread s R) : x%2=1 := by
  obtain ⟨u,_,rfl⟩ := mem_map.mp hx
  simp [raiseBy,base,scale,Nat.add_mod,Nat.mul_mod]

theorem spread_nodup (hs : s.Nodup) : (spread s R).Nodup := by
  apply hs.map
  intro a b h
  exact Nat.eq_of_mul_eq_mul_left (scale_pos s) (Nat.add_left_cancel h)

theorem base_large (s : Multiset ℕ) (R : ℕ) :
    scale s*s.sum + s.card + 4 < base s R := by
  have ht := Nat.mul_le_mul_right (s.card+4) (show 1 ≤ scale s from scale_pos s)
  unfold base
  linarith [Nat.zero_le (scale s * (R*s.sum))]

theorem spread_bounds (hx : x ∈ spread s R) :
    base s R ≤ x ∧ x ≤ base s R + scale s*s.sum := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (Nat.mul_le_mul_left _
    (le_sum_of_mem hu)) _⟩

theorem spread_ratio (hx : x ∈ spread s R) (hy : y ∈ spread s R) :
    R*x ≤ (R+1)*y := by
  have hh : R*(scale s*s.sum) ≤ base s R := by
    unfold base
    nlinarith
  have := Nat.mul_le_mul_left R (spread_bounds hx).2
  have := Nat.mul_le_mul_left (R+1) (spread_bounds hy).1
  linarith

end SeparableParts
