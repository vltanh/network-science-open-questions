module

public import StarGap.ContactDefs
public import StarGap.Signed

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {Ω M : Type}

theorem conditioned_sum (S : Finset Ω) (w : Ω → ℝ) (A : Ω → Prop)
    (h : 0 < eventMass S w A) :
    ∑ x ∈ S, conditioned S w A x = 1 := by
  simp only [conditioned, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h.ne'

theorem conditioned_nonneg (S : Finset Ω) (w : Ω → ℝ) (A : Ω → Prop)
    (hw : ∀ x ∈ S, 0 ≤ w x) (x : Ω) (hx : x ∈ S) :
    0 ≤ conditioned S w A x :=
  div_nonneg (mul_nonneg (hw x hx) (hit_nonneg _)) (eventMass_nonneg S w A hw)

/-- A finite collection of independent good blocks with conditionally independent
accepted bridges is a probability law. See `sec:blocks`. -/
theorem blockLaw_total {B R : Type} (n : ℕ) (U : Finset B) (V : Finset R)
    (b : B → ℝ) (r : R → ℝ) (good : B → Prop) (accept : B → B → R → Prop)
    (hb : ∀ x ∈ U, 0 ≤ b x) (hr : ∀ y ∈ V, 0 ≤ r y)
    (hg : 0 < eventMass U b good)
    (ha : ∀ x ∈ U, ∀ y ∈ U, good x → good y → 0 < eventMass V r (accept x y)) :
    (∀ ω ∈ blockSpace n U V, 0 ≤ blockLaw n U V b r good accept ω) ∧
    ∑ ω ∈ blockSpace n U V, blockLaw n U V b r good accept ω = 1 := by
  constructor
  · intro ω hω
    obtain ⟨h₁,h₂⟩ := mem_product.mp hω
    exact mul_nonneg
      (prod_nonneg fun i _ => conditioned_nonneg U b good hb _ (Fintype.mem_piFinset.mp h₁ i))
      (prod_nonneg fun i _ => conditioned_nonneg V r _ hr _ (Fintype.mem_piFinset.mp h₂ i))
  · unfold blockSpace
    rw [sum_product]
    let φ : B → ℝ := conditioned U b good
    calc
      _ = ∑ X ∈ (Fintype.piFinset fun _ : Fin (n+1) => U), ∏ i, φ (X i) := by
        refine sum_congr rfl fun X hX => ?_
        simp only [blockLaw, ← mul_sum, φ]
        by_cases hx : ∀ i, good (X i)
        · have hnorm :
              (∑ Y ∈ (Fintype.piFinset fun _ : Fin n => V),
                ∏ i, conditioned V r (accept (X i.castSucc) (X i.succ)) (Y i)) = 1 := by
            rw [← prod_univ_sum (fun _ : Fin n => V)
              (fun i y => conditioned V r (accept (X i.castSucc) (X i.succ)) y)]
            exact prod_eq_one fun i _ => conditioned_sum _ _ _
              (ha _ (Fintype.mem_piFinset.mp hX _) _ (Fintype.mem_piFinset.mp hX _) (hx _) (hx _))
          rw [hnorm, mul_one]
        · obtain ⟨i,hi⟩ := not_forall.mp hx
          have hzero : ∏ j, conditioned U b good (X j) = 0 :=
            prod_eq_zero (mem_univ i) (by simp [conditioned, hi])
          rw [hzero, zero_mul]
      _ = _ := by
        rw [← prod_univ_sum (fun _ : Fin (n+1) => U) (fun _ x => φ x)]
        exact prod_eq_one fun _ _ => conditioned_sum _ _ _ hg

/-- The binomial expansion of the intersection moment, indexed by all
prescribed sets of marks. See `eq:series`. -/
theorem contactExpansion {Ω M : Type} (S : Finset Ω) (w : Ω → ℝ) (A : Finset M)
    (mark : Ω → M → Prop) (z : ℝ) :
    (∑ ω ∈ S, w ω * (z+1)^#(marked mark A ω)) =
      ∑ L ∈ A.powerset, z^#L * eventMass S w (allMarked mark L) := by
  have hexp (ω : Ω) :
      (z+1)^#(marked mark A ω) = ∑ L ∈ A.powerset, z^#L * hit (allMarked mark L ω) := by
    have he : (marked mark A ω).powerset =
        A.powerset.filter (fun L => allMarked mark L ω) := by
      ext L
      rw [mem_filter]
      simp only [marked, mem_powerset, mem_filter, allMarked, subset_iff]
      exact ⟨fun h => ⟨fun _ hx => (h hx).1, fun _ hx => (h hx).2⟩,
        fun h _ hx => ⟨h.1 hx, h.2 _ hx⟩⟩
    rw [← prod_const, prod_add_one (f := fun _ => z), he, sum_filter]
    refine sum_congr rfl fun L _ => ?_
    by_cases h : allMarked mark L ω <;> simp [h]
  simp only [hexp, eventMass, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

section Ordered

variable [LinearOrder M]

theorem split_minimum (A : Finset M) (g : Finset M → ℝ) :
    (∑ J ∈ A.powerset, g J) = g ∅ +
    ∑ m ∈ A, ∑ J ∈ (A.filter (m < ·)).powerset, g (insert m J) := by
  rw [← add_sum_erase _ g (mem_powerset.mpr (empty_subset A)), sum_sigma']
  congr 1
  symm
  refine sum_bij (fun x _ => insert x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨m,J⟩ hx
    obtain ⟨hm,hJ⟩ := mem_sigma.mp hx
    exact mem_erase.mpr ⟨(insert_nonempty _ _).ne_empty, mem_powerset.mpr
      (insert_subset hm ((mem_powerset.mp hJ).trans (filter_subset _ _)))⟩
  · rintro ⟨m,J⟩ hx ⟨n,K⟩ hy he
    obtain ⟨_, hJ⟩ := mem_sigma.mp hx
    obtain ⟨_, hK⟩ := mem_sigma.mp hy
    change insert m J = insert n K at he
    have hjs (u) (hu : u ∈ J) : m < u := (mem_filter.mp (mem_powerset.mp hJ hu)).2
    have hks (u) (hu : u ∈ K) : n < u := (mem_filter.mp (mem_powerset.mp hK hu)).2
    have hmn : m = n := by
      by_contra hmn
      have hm := (mem_insert.mp (show m ∈ insert n K by rw [← he]; simp)).resolve_left hmn
      have hn := (mem_insert.mp (show n ∈ insert m J by rw [he]; simp)).resolve_left (Ne.symm hmn)
      exact (hjs n hn).not_ge (hks m hm).le
    subst n
    have hmJ : m ∉ J := fun hm => (lt_irrefl _) (hjs _ hm)
    have hmK : m ∉ K := fun hm => (lt_irrefl _) (hks _ hm)
    have hJK := congrArg (fun L : Finset M => L.erase m) he
    simp only [erase_insert hmJ, erase_insert hmK] at hJK
    subst K
    rfl
  · intro J hJ
    obtain ⟨hne,hsub⟩ := mem_erase.mp hJ
    let m := J.min' (ne_empty_iff_nonempty.mp hne)
    have hm : m ∈ J := J.min'_mem _
    have hj : J.erase m ⊆ A.filter (m < ·) := by
      intro x hx
      obtain ⟨hxm,hx'⟩ := mem_erase.mp hx
      exact mem_filter.mpr ⟨mem_powerset.mp hsub hx',
        lt_of_le_of_ne (J.min'_le x hx') (Ne.symm hxm)⟩
    refine ⟨⟨m, J.erase m⟩, mem_sigma.mpr
      ⟨mem_powerset.mp hsub hm, mem_powerset.mpr hj⟩, ?_⟩
    exact insert_erase hm

theorem series_recursion (A : Finset M) (f : M → ℝ) (K : M → M → ℝ) (z : ℝ) :
    (∑ J ∈ A.powerset, z^#J * markCost f K J) =
      1 + ∑ m ∈ A, z * f m *
        ∑ J ∈ (A.filter (m < ·)).powerset, z^#J * markCost (K m) K J := by
  rw [split_minimum]
  have h : z^#(∅ : Finset M) * markCost f K ∅ = 1 := by simp [markCost, orderedCost]
  rw [h]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hlt (v) (hv : v ∈ J) : m < v := (mem_filter.mp (mem_powerset.mp hJ hv)).2
  have hnot : m ∉ J := fun hm => (lt_irrefl _) (hlt m hm)
  rw [card_insert_of_notMem hnot, pow_succ, markCost, markCost,
    sort_insert _ (fun v hv => (hlt v hv).le) hnot, orderedCost]
  ring

end Ordered

/-- Summing the transition weights over arbitrary increasing lists. See `sec:contacts`. -/
theorem rowSeries {M : Type} [LinearOrder M] (A : Finset M)
    (f : M → ℝ) (K : M → M → ℝ) (F L z : ℝ)
    (h : rowBound A f K F L) (hz : 0 ≤ z) (hc : z * L < 1) :
    (∑ J ∈ A.powerset, z^#J * markCost f K J) ≤ 1 + z * F / (1 - z * L) := by
  have hd := sub_pos.mpr hc
  obtain ⟨hf,hK,hf',hK'⟩ := h
  have hbound (n : ℕ) : ∀ U : Finset M, U ⊆ A → #U ≤ n →
      ∀ g : M → ℝ, (∀ m ∈ U, 0 ≤ g m) →
      (∑ J ∈ U.powerset, z^#J * markCost g K J) ≤ 1 + z * (∑ m ∈ U, g m) / (1-z*L) := by
    induction n with
    | zero =>
      intro U _ hn g _
      have hu := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      simp [hu, markCost, orderedCost]
    | succ n ih =>
      intro U hU hn g hg
      rw [series_recursion]
      apply add_le_add_right
      rw [mul_sum, div_eq_mul_inv, sum_mul]
      refine sum_le_sum fun m hm => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hz (hg m hm))
      let V := U.filter (m < ·)
      have hVA : V ⊆ A := (filter_subset _ _).trans hU
      have hlt : #V < #U := by
        have hsub : V ⊆ U := filter_subset _ _
        exact card_lt_card ((ssubset_iff_of_subset hsub).mpr
          ⟨m,hm,fun hh => (lt_irrefl _) (mem_filter.mp hh).2⟩)
      have htail := ih V hVA (by omega) (K m)
        (fun m' hm' => hK m (hU hm) m' (hVA hm'))
      have hrow : (∑ m' ∈ V, K m m') ≤ L :=
        (sum_le_sum_of_subset_of_nonneg hVA
          (fun m' hm' _ => hK m (hU hm) m' hm')).trans (hK' m (hU hm))
      refine htail.trans ?_
      calc
        _ ≤ 1 + z*L/(1-z*L) := by
          exact add_le_add_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrow hz) hd.le) _
        _ = _ := by field_simp; ring
  exact (hbound #A A (Subset.refl A) le_rfl f hf).trans
    (add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf' hz) hd.le) _)

/-- A finite-horizon estimate for the sample of blocks and bridges, uniform in
the number of units when the row bounds are uniform. See `thm:upper`. -/
theorem blockMoment {B R E M : Type} [LinearOrder M] (n : ℕ)
    (U : Finset B) (V : Finset R) (b : B → ℝ) (r : R → ℝ)
    (good : B → Prop) (accept : B → B → R → Prop)
    (hb : ∀ x ∈ U, 0 ≤ b x) (hr : ∀ y ∈ V, 0 ≤ r y)
    (hg : 0 < eventMass U b good)
    (ha : ∀ x ∈ U, ∀ y ∈ U, good x → good y → 0 < eventMass V r (accept x y))
    (A : Finset M) (mark : BlockSample B R n → M → Prop) (edge : M → E)
    (P : Finset E) (Q : BlockSample B R n → Finset E) (f : M → ℝ) (K : M → M → ℝ)
    (F L p : ℝ) (hp : 0 < p) (hp' : p < 1) (hc : (p⁻¹-1)*L < 1)
    (hrows : rowBound A f K F L)
    (he : ∀ ω ∈ blockSpace n U V, 0 < blockLaw n U V b r good accept ω →
      describes A mark edge P Q ω)
    (hj : contactBound (blockSpace n U V) (blockLaw n U V b r good accept) A mark f K) :
    (∑ ω ∈ blockSpace n U V, blockLaw n U V b r good accept ω * (p⁻¹)^#(P ∩ Q ω)) ≤
      1 + (p⁻¹-1) * F / (1 - (p⁻¹-1)*L) := by
  let z := p⁻¹-1
  have hz : 0 ≤ z := sub_nonneg.mpr ((one_le_inv₀ hp).mpr hp'.le)
  have hh := (blockLaw_total n U V b r good accept hb hr hg ha).1
  calc
    _ = ∑ ω ∈ blockSpace n U V, blockLaw n U V b r good accept ω *
          (z+1)^#(marked mark A ω) := by
      refine sum_congr rfl fun ω hω => ?_
      rcases (hh ω hω).eq_or_lt with h0|hpos
      · rw [← h0, zero_mul, zero_mul]
      have h := he ω hω hpos
      have hcard : #(P ∩ Q ω) = #(marked mark A ω) := by
        rw [← h.1]
        exact card_image_of_injOn h.2
      rw [hcard, show z + 1 = p⁻¹ from sub_add_cancel _ _]
    _ = _ := contactExpansion _ _ _ _ _
    _ ≤ ∑ L ∈ A.powerset, z^#L * markCost f K L :=
      sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (hj J hJ) (pow_nonneg hz _)
    _ ≤ _ := rowSeries _ _ _ _ _ _ hrows hz hc

/-- Cubic error allowance in the row test with x = 1/(D-1). See `eq:rows`. -/
theorem rowContraction (x e p L : ℝ) (hx : 0 < x) (he : 0 ≤ e)
    (hp : x+e ≤ p) (hp' : p < 1) (hl : L ≤ x+x^2+e) : (p⁻¹-1)*L < 1 := by
  have hxp : x ≤ p := by linarith
  have hpos := hx.trans_le hxp
  have hle : L ≤ p+p^2 := by
    linarith only [hl, hp, pow_le_pow_left₀ hx.le hxp 2]
  have hs : 0 ≤ p⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hpos).mpr hp'.le)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hs)
  have hi : (p⁻¹-1)*(p+p^2) = 1-p^2 := by field_simp; ring
  rw [hi]
  exact sub_lt_self _ (by positivity)

end StarGap
