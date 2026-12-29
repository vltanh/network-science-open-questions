module

public import RankTilt.Occupancy
public import RankTilt.OuterForm
public import RankTilt.FixedSize

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m ℓ D t : ℕ} {J H L R : V → Finset V}

def contact (J : V → Finset V) (a : ℝ) (i j : V) : ℝ := a * tie J i j

private theorem tie_univ (H : V → Finset V) (i : V) (f : V → ℝ) :
    (∑ j, tie H i j * f j) = ∑ j ∈ H i, f j := by
  simp only [tie,ite_mul,one_mul,zero_mul,←sum_filter]
  rw [show univ.filter (· ∈ H i) = H i by ext; simp]

theorem contact_bound {a : ℝ} (ha : 0 ≤ a) (hD : ∀ i, (J i).card ≤ D)
    (hs : ∀ i j, j ∈ J i ↔ i ∈ J j) :
    boundedMatrix (contact J a) a (a*D) := by
  have hr (i : V) : (∑ j, contact J a i j) ≤ a*D := by
    unfold contact
    rw [←mul_sum]
    have h₁ := tie_univ J i (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul] at h₁
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hD i)) ha
  refine ⟨ha,by positivity,fun i j => ?_,hr,fun j => ?_⟩
  · unfold contact tie
    split <;> simp [ha]
  refine Eq.trans_le (sum_congr rfl fun i _ => ?_) (hr j)
  unfold contact tie
  simp only [hs i j]

theorem contact_tame {a : ℝ} (ha : 0 ≤ a) (hD : ∀ i, (J i).card ≤ D)
    {π : Fin m ≃ V} (h : capped D J π) (ht : t ∈ Ioc 0 m) :
    tame (contact J a) ((t:ℝ)/m) (a*absLoad m D t) univ (sites (block m) π t) := by
  let S := sites (block m) π t
  let p := (t:ℝ)/m
  have hp : 0 ≤ p := by unfold p; positivity
  intro i
  have hh (j : V) : |bit p S j| ≤ (if j ∈ S then 1 else 0) + p := by
    unfold bit
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hp,abs_of_nonneg (by split <;> norm_num)])
  simp only [contact,mul_assoc,←mul_sum,tie_univ J i]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => hh j).trans ?_) ha
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  exact add_le_add (h _ ht i) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD i)) hp)

omit [Fintype V] in
theorem block_bit (π : Fin m ≃ V) (t : ℕ) (i : V) :
    bit ((t:ℝ)/m) (sites (block m) π t) i = centredSite π t i := by
  simp [bit,sites_mem,block,centredSite,present,alive]

def pairForm (H : V → Finset V) (i j : V) : ℝ := tie H i j / 2

theorem pair_form (h : pairModel (2*ℓ) H) (π : Fin m ≃ V) (t : ℕ) :
    quadForm (pairForm H) ((t:ℝ)/m) univ (sites (block m) π t) = pairComponent H t π := by
  let Y := centredSite π t
  have ht (i j) : (if i = j then 0 else pairForm H i j * Y i * Y j) =
      (1/2:ℝ) * (tie H i j * (Y i * Y j)) := by
    split
    · subst j
      simp [tie,h.2.1 i]
    unfold pairForm
    ring
  dsimp only [Y] at ht
  simp only [quadForm,block_bit,ht,←mul_sum,tie_univ,pairComponent]
  ring

def opposite (L R : V → Finset V) (g i j : V) : ℝ := tie L g i * tie R g j

theorem opposite_model (h : pairSplit ℓ H L R) (hj : contactModel D J L R) :
    outerMatrix (contact J 4) (opposite L R) := by
  constructor
  · intro g i j hh
    have hi : i ∈ L g := by by_contra hn; simp [opposite,tie,hn] at hh
    have hg : j ∈ R g := by by_contra hn; simp [opposite,tie,hn] at hh
    obtain ⟨a,b,c⟩ := h.distinct hi hg
    exact ⟨b.symm,c.symm,a⟩
  intro i j
  have he (g : V) : |opposite L R g i j| = if i ∈ L g ∧ j ∈ R g then 1 else 0 := by
    by_cases hi : i ∈ L g <;> by_cases hj : j ∈ R g <;> simp [opposite,tie,hi,hj]
  simp only [he,sum_boole]
  refine (Nat.cast_le (α:=ℝ) |>.mpr (hj.2.2 i j)).trans_eq ?_
  unfold contact tie
  split <;> norm_num

theorem gated_form (L R : V → Finset V) (π : Fin m ≃ V) (t : ℕ) :
    outerForm (opposite L R) ((t:ℝ)/m) (sites (block m) π t) = gated L R t π := by
  let S := sites (block m) π t
  let p := (t:ℝ)/m
  let Y := centredSite π t
  have he (g i j : V) : (if g ∈ S then 0 else opposite L R g i j * Y i * Y j) =
      tie L g i * (tie R g j * ((1-p)*(Y i * Y j) - Y i * Y j * Y g)) := by
    have hg : Y g = (if g ∈ S then 1 else 0)-p := (block_bit π t g).symm
    rw [hg,opposite]
    split <;> ring
  dsimp only [S,p,Y] at he
  simp only [outerForm,block_bit,he,tie_univ,sum_sub_distrib,←mul_sum,
    gated,outerComponent,tripleComponent]

end RankTilt
