module

public import RankTilt.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} {p : ℝ} {I : Finset V} {g h : Finset V → ℝ}

theorem bern_congr (hh : ∀ S ⊆ I, g S = h S) :
    bern p I g = bern p I h := by
  exact sum_congr rfl fun S hS => congrArg _ (hh S (mem_powerset.mp hS))

theorem bern_mono (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : ∀ S ⊆ I, g S ≤ h S) :
    bern p I g ≤ bern p I h := by
  have hp₀ := hp.1
  have hp₁ := sub_nonneg.mpr hp.2
  exact sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (hh S (mem_powerset.mp hS)) (by positivity)

theorem bern_const (p : ℝ) (I : Finset V) (c : ℝ) :
    bern p I (fun _ => c) = c := by
  unfold bern
  rw [←sum_mul]
  have h := prod_add (fun _ => p) (fun _ => 1-p) I
  simp only [add_sub_cancel,prod_const_one,prod_const] at h
  have h₁ : (∑ S ∈ I.powerset, p^S.card*(1-p)^(I.card-S.card)) = 1 := by
    refine Eq.trans ?_ h.symm
    exact sum_congr rfl fun _ hS => by rw [card_sdiff_of_subset (mem_powerset.mp hS)]
  rw [h₁,one_mul]

theorem bern_le (hp : p ∈ Set.Icc (0:ℝ) 1) {c : ℝ} (hh : ∀ S ⊆ I, g S ≤ c) :
    bern p I g ≤ c := (bern_mono hp hh).trans_eq (bern_const p I c)

theorem bern_add (p : ℝ) (I : Finset V) (g h : Finset V → ℝ) :
    bern p I (fun S => g S + h S) = bern p I g + bern p I h := by
  simp only [bern,mul_add,sum_add_distrib]

theorem bern_scale (p c : ℝ) (I : Finset V) (g : Finset V → ℝ) :
    bern p I (fun S => c*g S) = c*bern p I g := by
  unfold bern
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem bern_mul (p c : ℝ) (I : Finset V) (g : Finset V → ℝ) :
    bern p I (fun S => g S*c) = bern p I g*c := by simp only [bern,sum_mul,mul_assoc]

theorem bern_sum {W : Type} (p : ℝ) (I : Finset V) (J : Finset W) (g : W → Finset V → ℝ) :
    bern p I (fun S => ∑ i ∈ J, g i S) = ∑ i ∈ J, bern p I (g i) := by
  simp only [bern,mul_sum]
  rw [sum_comm]

theorem bern_swap {W : Type} (p q : ℝ) (I : Finset V) (J : Finset W)
    (g : Finset V → Finset W → ℝ) :
    bern p I (fun S => bern q J (g S)) = bern q J (fun T => bern p I (fun S => g S T)) := by
  simp only [bern,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem bern_exp (hp : p ∈ Set.Icc (0:ℝ) 1) (I : Finset V) (g : Finset V → ℝ) :
    Real.exp (bern p I g) ≤ bern p I (fun S => Real.exp (g S)) := by
  let z := bern p I g
  have h (S : Finset V) : (g S + (1-z)) * Real.exp z ≤ Real.exp (g S) := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (g S-z)) (Real.exp_pos z).le
    rw [←Real.exp_add,sub_add_cancel] at h₁
    linarith
  have h₁ := bern_mono hp (I:=I) (fun S _ => h S)
  rw [bern_mul,bern_add,bern_const,show bern p I g + (1-z) = 1 by unfold z; ring,one_mul] at h₁
  exact h₁

variable [DecidableEq V] {J A B : Finset V}

theorem bern_union (p : ℝ) (hd : Disjoint A B) (g : Finset V → ℝ) :
    bern p (A ∪ B) g = bern p A (fun X => bern p B (fun Y => g (X ∪ Y))) := by
  simp only [bern,mul_sum]
  rw [← sum_product']
  symm
  refine sum_bij (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hx) (mem_powerset.mp hy))
  · intro z hz w hw he
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨hx',hy'⟩ := mem_product.mp hw
    simp only [mem_powerset] at hx hy hx' hy'
    rw [disjoint_left] at hd
    apply Prod.ext <;> ext i <;> have hh := mem_union (a:=i) (s:=z.1) (t:=z.2)
    all_goals rw [he,mem_union] at hh; grind
  · intro S hS
    refine ⟨(S ∩ A,S ∩ B),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    rw [←inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hS)]
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    simp only [mem_powerset] at hx hy
    have h₁ := card_le_card hx
    have h₂ := card_le_card hy
    have h₃ := Disjoint.mono hx hy hd
    rw [card_union_of_disjoint hd,card_union_of_disjoint h₃,
      show A.card+B.card-(z.1.card+z.2.card) = A.card-z.1.card+(B.card-z.2.card) by omega,
      pow_add,pow_add]
    ring

theorem bern_split (p : ℝ) (hj : J ⊆ I) (g : Finset V → ℝ) :
    bern p I g = bern p J (fun X => bern p (I \ J) (fun Y => g (X ∪ Y))) := by
  rw [← bern_union p disjoint_sdiff,union_sdiff_of_subset hj]

theorem bern_project (p : ℝ) (hj : J ⊆ I) (g : Finset V → ℝ) :
    bern p I (fun S => g (S ∩ J)) = bern p J g := by
  rw [bern_split p hj]
  refine bern_congr (fun X hX => ?_)
  rw [← bern_const p (I \ J) (g X)]
  refine bern_congr (fun Y hY => ?_)
  have h : (X ∪ Y) ∩ J = X := by
    ext i
    simp only [mem_inter,mem_union]
    grind
  rw [h]

theorem bern_pattern (p : ℝ) (hj : J ⊆ I) (ha : A ⊆ J) :
    bern p I (fun S => if S ∩ J = A then (1:ℝ) else 0) =
      p^A.card * (1-p)^(J.card-A.card) := by
  rw [bern_project p hj (fun T => if T = A then (1:ℝ) else 0)]
  simp [bern,ha]

theorem bern_pair {i j : V} (hi : i ∈ I) (hj : j ∈ I) (he : i ≠ j) :
    bern (1/2) I (fun S => if i ∉ S ∧ j ∈ S then (1:ℝ) else 0) = 1/4 := by
  have h := bern_pattern (A:={j}) (1/2) (show ({i,j} : Finset V) ⊆ I by
    exact insert_subset hi (singleton_subset_iff.mpr hj))
    (by simp)
  have h₁ (S : Finset V) : S ∩ {i,j} = {j} ↔ i ∉ S ∧ j ∈ S := by
    simp only [Finset.ext_iff,mem_inter,mem_insert,mem_singleton]
    grind
  norm_num [h₁,he] at h
  exact h

theorem bern_triple {g i j : V} (hg : g ∈ I) (hi : i ∈ I) (hj : j ∈ I)
    (hgi : g ≠ i) (hgj : g ≠ j) (hij : i ≠ j) :
    bern (1/2) I (fun S => if g ∈ S ∧ i ∉ S ∧ j ∉ S then (1:ℝ) else 0) = 1/8 := by
  have h := bern_pattern (A:={g}) (1/2) (show ({g,i,j} : Finset V) ⊆ I by
    exact insert_subset hg (insert_subset hi (singleton_subset_iff.mpr hj)))
    (by simp)
  have h₁ (S : Finset V) : S ∩ {g,i,j} = {g} ↔ g ∈ S ∧ i ∉ S ∧ j ∉ S := by
    simp only [Finset.ext_iff,mem_inter,mem_insert,mem_singleton]
    grind
  norm_num [h₁,hgi,hgj,hij] at h
  exact h

end RankTilt
