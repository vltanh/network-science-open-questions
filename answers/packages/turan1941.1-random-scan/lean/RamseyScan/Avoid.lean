module

public import RamseyScan.Bounds

public section

namespace RamseyScan

open Finset Real

variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    {w : α → ℝ} {E : ι → Finset α} {N : ι → Finset ι}

omit [Fintype α] [DecidableEq α] in
theorem mass_nonneg (hw : ∀ x, 0 ≤ w x) (A : Finset α) : 0 ≤ mass w A :=
  sum_nonneg fun x _ => hw x

omit [Fintype α] [DecidableEq α] in
theorem mass_mono (hw : ∀ x, 0 ≤ w x) {A B : Finset α} (h : A ⊆ B) :
    mass w A ≤ mass w B := sum_le_sum_of_subset_of_nonneg h fun x _ _ => hw x

omit [Fintype α] in
theorem mass_union (hw : ∀ x, 0 ≤ w x) (A B : Finset α) :
    mass w (A ∪ B) ≤ mass w A + mass w B := by
  have h : mass w (A ∪ B) + mass w (A ∩ B) = mass w A + mass w B := sum_union_inter
  linarith [mass_nonneg hw (A ∩ B)]

omit [Fintype α] in
theorem mass_cover (hw : ∀ x, 0 ≤ w x) (A : ι → Finset α) (S : Finset ι) :
    mass w (S.biUnion A) ≤ ∑ i ∈ S, mass w (A i) := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (mass_union hw _ _).trans (add_le_add le_rfl ih)

omit [DecidableEq ι] in
theorem clear_anti (E : ι → Finset α) {S D : Finset ι} (hs : D ⊆ S) :
    clear E S ⊆ clear E D := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hx).2 i (hs hi)⟩

theorem mass_restore (hw : ∀ x, 0 ≤ w x) (E : ι → Finset α)
    (A : Finset α) (S D : Finset ι) :
    mass w (A ∩ clear E D) ≤ mass w (A ∩ clear E S) +
      ∑ j ∈ S \ D, mass w (A ∩ E j ∩ clear E D) := by
  let J (j : ι) := A ∩ E j ∩ clear E D
  have sub : A ∩ clear E D ⊆ (A ∩ clear E S) ∪ ((S \ D).biUnion J) := by
    intro x hx
    obtain ⟨ha,hd⟩ := mem_inter.mp hx
    by_cases h : ∀ i ∈ S, x ∉ E i
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
    push Not at h
    obtain ⟨i,hi,hx'⟩ := h
    have hn : i ∉ D := fun he => (mem_filter.mp hd).2 i he hx'
    exact mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨i,mem_sdiff.mpr ⟨hi,hn⟩,mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hx'⟩,hd⟩⟩))
  exact (mass_mono hw sub).trans ((mass_union hw _ _).trans
    (add_le_add le_rfl (mass_cover hw J _)))

theorem drop_neighbours (hw : ∀ x, 0 ≤ w x) (E : ι → Finset α) (S D : Finset ι)
    (hsmall : ∑ j ∈ S \ D, mass w (E j) ≤ 1/4)
    (he : ∀ j ∈ S \ D, mass w (E j ∩ clear E D) ≤ 2*mass w (E j)*mass w (clear E D)) :
    mass w (clear E D) ≤ 2 * mass w (clear E S) := by
  have h := mass_restore hw E univ S D
  simp only [univ_inter] at h
  have hsum := sum_le_sum he
  rw [← sum_mul,← mul_sum] at hsum
  have hpos := mass_nonneg hw (clear E D)
  nlinarith [mul_le_mul_of_nonneg_right hsmall hpos]

omit [Fintype α] [DecidableEq α] in
theorem drop_disjoint (S D : Finset ι) : Disjoint (S \ D) D :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

theorem LocalLaw.upper (hl : LocalLaw w E N) (hw : ∀ x, 0 ≤ w x)
    (hn : ∀ i, ∑ j ∈ N i, mass w (E j) ≤ 1/8)
    (i : ι) (S : Finset ι) (hi : i ∉ S) :
    mass w (E i ∩ clear E S) ≤ 2 * mass w (E i) * mass w (clear E S) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let D := S \ N i
    have sub : D ⊆ S := sdiff_subset
    have hd := hl.2.1 i D (fun he => hi (sub he)) (drop_disjoint _ _)
    have small : ∑ j ∈ S \ D, mass w (E j) ≤ 1/4 := by
      have sub' : S \ D ⊆ N i := by
        rw [show D = S \ N i from rfl,sdiff_sdiff_self_left]
        exact inter_subset_right
      exact (sum_le_sum_of_subset_of_nonneg sub' (fun j _ _ =>
        mass_nonneg hw (E j))).trans ((hn i).trans (by norm_num))
    have drop : mass w (clear E D) ≤ 2 * mass w (clear E S) := by
      apply drop_neighbours hw E S D small
      intro j hj
      obtain ⟨hjs,hjd⟩ := mem_sdiff.mp hj
      exact ih D (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun he => hjd (he.symm ▸ hjs)⟩) _ hjd
    calc
      _ ≤ mass w (E i ∩ clear E D) :=
        mass_mono hw (inter_subset_inter Subset.rfl (clear_anti E sub))
      _ = mass w (E i) * mass w (clear E D) := hd
      _ ≤ mass w (E i) * (2 * mass w (clear E S)) :=
        mul_le_mul_of_nonneg_left drop (mass_nonneg hw _)
      _ = _ := by ring

theorem LocalLaw.pair_upper (hl : LocalLaw w E N) (hw : ∀ x, 0 ≤ w x)
    (hn : ∀ i, ∑ j ∈ N i, mass w (E j) ≤ 1/8)
    (i j : ι) (hj : j ∈ N i) (S : Finset ι) (hi : i ∉ S) (hjs : j ∉ S) :
    mass w (E i ∩ E j ∩ clear E S) ≤ 2 * mass w (E i ∩ E j) * mass w (clear E S) := by
  let D := S \ (N i ∪ N j)
  have sub : D ⊆ S := sdiff_subset
  have hd := hl.2.2 i j hj D (fun he => hi (sub he))
    (fun he => hjs (sub he)) (drop_disjoint _ _)
  have small : ∑ j ∈ S \ D, mass w (E j) ≤ 1/4 := by
    have sub' : S \ D ⊆ N i ∪ N j := by
      rw [show D = S \ (N i ∪ N j) from rfl,sdiff_sdiff_self_left]
      exact inter_subset_right
    apply (sum_le_sum_of_subset_of_nonneg sub' (fun t _ _ =>
      mass_nonneg hw (E t))).trans
    have hsum := sum_union_inter (s₁ := N i) (s₂ := N j) (f := fun t => mass w (E t))
    have nn : 0 ≤ ∑ t ∈ N i ∩ N j, mass w (E t) :=
      sum_nonneg fun _ _ => mass_nonneg hw _
    linarith [hn i,hn j]
  have drop := drop_neighbours hw E S D small
    (fun t ht => hl.upper hw hn _ _ (mem_sdiff.mp ht).2)
  calc
    _ ≤ mass w (E i ∩ E j ∩ clear E D) :=
      mass_mono hw (inter_subset_inter Subset.rfl (clear_anti E sub))
    _ = mass w (E i ∩ E j) * mass w (clear E D) := hd
    _ ≤ mass w (E i ∩ E j) * (2 * mass w (clear E S)) :=
      mul_le_mul_of_nonneg_left drop (mass_nonneg hw _)
    _ = _ := by ring

theorem LocalLaw.lower (hl : LocalLaw w E N) (hw : ∀ x, 0 ≤ w x)
    (hn : ∀ i, ∑ j ∈ N i, mass w (E j) ≤ 1/8)
    (i : ι) (S : Finset ι) (hi : i ∉ S) :
    (mass w (E i) - 2 * ∑ j ∈ N i, mass w (E i ∩ E j)) * mass w (clear E S) ≤
      mass w (E i ∩ clear E S) := by
  let D := S \ N i
  have sub : D ⊆ S := sdiff_subset
  have sub' : S \ D ⊆ N i := by
    rw [show D = S \ N i from rfl,sdiff_sdiff_self_left]
    exact inter_subset_right
  have hd := hl.2.1 i D (fun he => hi (sub he)) (drop_disjoint _ _)
  have hpair := sum_le_sum (s := S \ D) (fun j hj =>
    hl.pair_upper hw hn i j (sub' hj) D
      (fun he => hi (sub he)) (mem_sdiff.mp hj).2)
  rw [← sum_mul,← mul_sum] at hpair
  have hsum : ∑ j ∈ S \ D, mass w (E i ∩ E j) ≤ ∑ j ∈ N i, mass w (E i ∩ E j) :=
    sum_le_sum_of_subset_of_nonneg sub' fun _ _ _ => mass_nonneg hw _
  by_cases hc : 0 ≤ mass w (E i) - 2 * ∑ j ∈ N i, mass w (E i ∩ E j)
  · apply (mul_le_mul_of_nonneg_left (mass_mono hw (clear_anti E sub)) hc).trans
    have hco := mass_restore hw E (E i) S D
    have ha := mul_le_mul_of_nonneg_right hsum (mass_nonneg hw (clear E D))
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc)
      (mass_nonneg hw _)).trans (mass_nonneg hw _)

theorem avoidance {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (w : α → ℝ) (E : ι → Finset α) (N : ι → Finset ι)
    (hw : ∀ x, 0 ≤ w x) (ht : mass w univ = 1) (hl : LocalLaw w E N)
    (hs : ∀ i, mass w (E i) ≤ 1/8)
    (hn : ∀ i, ∑ j ∈ N i, mass w (E j) ≤ 1/8) (S : Finset ι) :
    mass w (clear E S) ≤ exp (∑ i ∈ S,
      ((2 * ∑ j ∈ N i, mass w (E i ∩ E j)) - mass w (E i))) := by
  induction S using Finset.induction_on with
  | empty => simpa [clear] using ht.le
  | @insert i S hi ih =>
    let z := 2 * ∑ j ∈ N i, mass w (E i ∩ E j)
    have hz : 0 ≤ z := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mass_nonneg hw _)
    have nn : 0 ≤ z - mass w (E i) + 1 := by linarith [hs i]
    have he : clear E (insert i S) = clear E S \ (E i ∩ clear E S) := by
      ext x
      simp [clear]
      tauto
    have hdec := sum_sdiff (f := w) (show E i ∩ clear E S ⊆ clear E S from inter_subset_right)
    change mass w (clear E S \ (E i ∩ clear E S)) +
      mass w (E i ∩ clear E S) = mass w (clear E S) at hdec
    rw [← he] at hdec
    have low := hl.lower hw hn i S hi
    rw [sum_insert hi,exp_add]
    apply le_trans _ (mul_le_mul (add_one_le_exp (z - mass w (E i))) ih
      (mass_nonneg hw _) (exp_pos _).le)
    change (mass w (E i) - z) * mass w (clear E S) ≤ _ at low
    linarith

theorem pgf_eval (μ z : ℝ) :
    pgf μ z = exp (μ * (z-1)) := by
  calc
    pgf μ z = ∑' r : ℕ, exp (-μ) * ((μ*z)^r / r.factorial) := by
      apply tsum_congr
      intro r
      rw [mul_pow]
      ring
    _ = exp (-μ) * exp (μ*z) := by
      rw [tsum_mul_left]
      congr 1
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    _ = exp (μ * (z-1)) := by rw [← exp_add]; congr 1; ring

theorem ideal_unblocked (y T : ℝ) :
    pgf (y * exp T) (1 - pgf (2*T) (1/2)) = exp (-y) := by
  rw [pgf_eval,pgf_eval,show (2*T)*(1/(2:ℝ)-1) = -T by ring]
  rw [show 1-exp (-T)-1 = -exp (-T) by ring,mul_neg,mul_assoc,
    ← exp_add,add_neg_cancel,exp_zero,mul_one]

end RamseyScan
