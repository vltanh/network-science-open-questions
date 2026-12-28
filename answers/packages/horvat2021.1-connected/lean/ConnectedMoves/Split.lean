module

public import ConnectedMoves.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ConnectedMoves

/-- A split factor from comparable neighborhoods, `lem:split`. -/
theorem split {V : Type} (E : V → V → Prop) (Z B : Finset V)
    (he : ∀ x y, E x y → E y x)
    (hz : Z.Nonempty) (hd : Disjoint Z B)
    (hc : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → E x y)
    (hf : ∀ x, x ∉ Z → x ∉ B → row E Z x = Z)
    (hp : ∀ x ∈ B, (row E Z x).Nonempty ∧ row E Z x ≠ Z)
    (hsub : ∀ x ∈ B, ∀ y, y ∉ Z → E x y → row E Z y ⊆ row E Z x)
    (hcomp : ∀ x ∈ B, (∃ y ∈ B, E x y) → ∀ w ∈ B,
      row E Z x ⊆ row E Z w ∨ row E Z w ⊆ row E Z x) :
    ∃ A L : Finset V, A ⊆ Z ∧ L ⊆ B ∧ Factor E A L := by
  classical
  have rz (x : V) : row E Z x ⊆ Z := filter_subset _ _
  let K := B.filter (fun x => ∃ y ∈ B, E x y)
  let D := insert Z (K.image (row E Z))
  obtain ⟨A,hA,hmin⟩ := exists_min_image D card ⟨Z,mem_insert_self _ _⟩
  have props : A ⊆ Z ∧ A.Nonempty ∧
      ∀ w ∈ B, A ⊆ row E Z w ∨ row E Z w ⊆ A := by
    rcases mem_insert.mp hA with h | h
    · rw [h]
      exact ⟨Subset.rfl,hz,fun w _ => Or.inr (rz w)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hw⟩ := mem_filter.mp hx
    exact ⟨rz _, (hp x hb).1, hcomp x hb hw⟩
  obtain ⟨haz,han,hord⟩ := props
  let L := B.filter (fun x => ¬ A ⊆ row E Z x)
  have lb : L ⊆ B := filter_subset _ _
  refine ⟨A,L,haz,lb,han,Disjoint.mono haz lb hd,?_,?_⟩
  · intro x hx y hy hne
    by_cases h : y ∈ Z
    · exact hc x (haz hx) y h hne
    have r : x ∈ row E Z y := by
      by_cases hb : y ∈ B
      · have hs : A ⊆ row E Z y := by
          by_contra hsub'
          exact hy (mem_filter.mpr ⟨hb,hsub'⟩)
        exact hs hx
      rw [hf y h hb]
      exact haz hx
    exact he y x (mem_filter.mp r).2
  · intro x hx y hxy
    obtain ⟨hb,hn⟩ := mem_filter.mp hx
    have hxA := (hord x hb).resolve_left hn
    by_cases hy : y ∈ Z
    · exact hxA (mem_filter.mpr ⟨hy,hxy⟩)
    have hr := hsub x hb y hy hxy
    have hyb : y ∈ B := by
      by_contra h
      rw [hf y hy h] at hr
      exact (hp x hb).2 (Subset.antisymm (rz x) hr)
    have hxk : x ∈ K := mem_filter.mpr ⟨hb,y,hyb,hxy⟩
    have hxd : row E Z x ∈ D := mem_insert_of_mem (mem_image_of_mem (row E Z) hxk)
    have eq := eq_of_subset_of_card_le hxA (hmin _ hxd)
    exact (hn (by rw [eq])).elim

/-- Rigidity of entries with nonzero additive weights, `lem:forced`. -/
theorem forced {V : Type} [Fintype V] (X Y : V → V → ℤ) (p : V → ℤ)
    (hx : ∀ i j, X i j = X j i) (hy : ∀ i j, Y i j = Y j i)
    (hd : ∀ i, ∑ j, X i j = ∑ j, Y i j)
    (hs : ∀ i j, 0 ≤ (p i + p j)*(X i j - Y i j)) :
    ∀ i j, p i + p j ≠ 0 → X i j = Y i j := by
  have left : ∑ i, ∑ j, p i * (X i j - Y i j) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [← mul_sum, sum_sub_distrib, hd, sub_self, mul_zero]
  have right : ∑ i, ∑ j, p j * (X i j - Y i j) = 0 := by
    rw [sum_comm]
    conv_lhs =>
      enter [2,j,2,i]
      rw [hx i j, hy i j]
    exact left
  have tot : ∑ i,  ∑ j, (p i + p j) * (X i j - Y i j) = 0 := by
    simp only [add_mul, sum_add_distrib, left, right, add_zero]
  intro i j h
  have s := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg (fun j _ => hs i j))).mp tot i (mem_univ _)
  have z := (sum_eq_zero_iff_of_nonneg (fun j _ => hs i j)).mp s j (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left h)

end ConnectedMoves
