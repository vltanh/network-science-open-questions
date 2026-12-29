module

public import DisjointDensity.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

/-- Near the upper bound the omitted mass and the side imbalance are small.
See `lem:capDeficit`. -/
theorem capDeficit (P K s t e q δ D : ℝ)
    (hp : 4 ≤ P) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : e ≤ s*t) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (htot : s+t+δ = 2*P) (hm : e+q+K-δ ≤ s*t)
    (hscore : P^2 ≤ K+D+P*(e/Real.sqrt (s*t))) (hpos : 0 < s*t) :
    q ≤ D ∧ P*δ ≤ 4*D ∧ (P-s)^2 ≤ 4*D ∧ (P-t)^2 ≤ 4*D := by
  let b := Real.sqrt (s*t)
  have hb : 0 < b := Real.sqrt_pos.mpr hpos
  have hb' : b^2 = s*t := Real.sq_sqrt hpos.le
  have hav : 2*b ≤ s+t := by nlinarith [sq_nonneg (s-t)]
  have hu : b ≤ P := by linarith
  let y := e / b
  have hy : y*b = e := div_mul_cancel₀ _ hb.ne'
  have hy' : y ≤ b := by nlinarith
  change P^2 ≤ K+D+P*y at hscore
  have h : P*(P-b)+q ≤ D+δ := by
    linarith only [hscore, hm, hb', hy, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy')]
  have h₀ : 0 ≤ P := by linarith
  have h₁ : P*δ ≤ 2*(D+δ-q) := by
    linarith only [h, mul_le_mul_of_nonneg_left hav h₀, congrArg (P * ·) htot]
  have h₂ : 4*δ ≤ P*δ := mul_le_mul_of_nonneg_right hp hδ
  have h₃ : P^2-s*t ≤ 4*D := by
    nlinarith only [h,h₁,h₂,hb',hq,hδ,sq_nonneg (P-b)]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · linarith only [h₃, congrArg (s * ·) htot, mul_nonneg hs hδ]
  · linarith only [h₃, congrArg (t * ·) htot, mul_nonneg ht hδ]

private theorem constants {a B r L : ℝ} (ha : 1 ≤ a) (hB : B ≤ a^2)
    (hr : 1 ≤ r) (hL : 100*a^4*r ≤ L) :
    let D := (B+1/2)*r^2
    8 ≤ L ∧ 4*D < (L/2)^2 ∧ 64*a^2*D < r*L ∧ r ≤ L/4 := by
  have ha' : 1 ≤ a^2 := one_le_pow₀ ha
  have ha'' : 1 ≤ a^4 := one_le_pow₀ ha
  have hr' : 0 < r := by linarith
  have hle : 100*r ≤ L := by nlinarith
  have hu : 64*a^2*((B+1/2)*r^2) < r*L := by
    have hgap : 64*(B+1/2) < 100*a^2 := by linarith
    linarith only [mul_lt_mul_of_pos_right hgap
      (show 0 < a^2*r^2 by exact mul_pos (by linarith) (by positivity)),
      mul_le_mul_of_nonneg_left hL hr'.le]
  dsimp only
  refine ⟨by linarith, ?_, hu, by linarith⟩
  by_cases h : 0 ≤ B+1/2
  · nlinarith only [hu, mul_le_mul_of_nonneg_right ha' (mul_nonneg h (sq_nonneg r)),
      mul_le_mul_of_nonneg_right hle (show 0 ≤ L by linarith), mul_pos hr' (show 0 < L by linarith)]
  · nlinarith [mul_neg_of_neg_of_pos (lt_of_not_ge h) (sq_pos_of_pos hr')]


variable {V : Type} [Fintype V]

private theorem minority {L δ q u : ℝ} {x y : V → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ L)
    (hcov : ∀ i, L-δ ≤ x i+y i)
    (hbl : ∑ i, min (x i) (y i) * (max (x i) (y i) - 1) ≤ q)
    (hl : 8 ≤ L) (hd : δ ≤ L/4) (hu : u = ∑ i, min (x i) (y i)) :
    0 ≤ u ∧ L*u ≤ 4*q ∧ ∀ i, L-(δ+u) ≤ max (x i) (y i) := by
  have hf (i : V) (_ : i ∈ univ) : 0 ≤ min (x i) (y i) := le_min (hx i).1 (hy i).1
  refine ⟨by rw [hu]; exact sum_nonneg hf, ?_, ?_⟩
  · have hb (i : V) (hi : i ∈ univ) :
        L * min (x i) (y i) ≤ 4 * (min (x i) (y i) * (max (x i) (y i) - 1)) := by
      have hle : L ≤ 4*(max (x i) (y i)-1) := by
        linarith only [hl, hd, hcov i, le_max_left (x i) (y i), le_max_right (x i) (y i)]
      linarith only [mul_le_mul_of_nonneg_right hle (hf i hi)]
    rw [hu, mul_sum]
    exact (sum_le_sum hb).trans (by rw [← mul_sum]; linarith only [hbl])
  · intro i
    have hu' : min (x i) (y i) ≤ u := by
      rw [hu]
      exact single_le_sum hf (mem_univ i)
    linarith only [hu', hcov i, min_add_max (x i) (y i)]


private theorem side_size (a : ℕ) (X : Finset V) {L K D s P u : ℝ}
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ L)
    (hp : P = a*L+K) (hl : 0 < L) (hd : 4*D < (L/2)^2)
    (hs : (P-s)^2 ≤ 4*D) (hsx : s ≤ K + ∑ i, x i)
    (hu : u = ∑ i, min (x i) (y i)) (hu' : u ≤ L/4)
    (hX : ∀ i, i ∉ X → x i ≤ y i) : a ≤ #X := by
  have hsum : (∑ i, x i) ≤ #X * L + u := by
    have he : (∑ i, if i ∈ X then L else (0:ℝ)) = #X * L := by simp
    rw [← he, hu, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    · exact (hx i).2.trans (le_add_of_nonneg_right (le_min (hx i).1 (hy i).1))
    · next hi => simp [min_eq_left (hX i hi)]
  have ht : P-s < L/2 := by nlinarith
  by_contra! hh
  have h : (#X:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hh
  linarith only [hsx, hp, hsum, ht, hu', hl, mul_le_mul_of_nonneg_right h hl.le]

private theorem budget {a B r c w : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ B) (hB : B ≤ a^2)
    (hr : 1 ≤ r) (hw : 0 ≤ w) (hw' : 8*a^2*w < r)
    (h : c * (r-w)^2 ≤ (B+1/2)*r^2) : c < B+1 := by
  have ha' : 1 ≤ a^2 := one_le_pow₀ ha
  have h₀ : 4 * (B+1)*w < r := by
    linarith only [hw', mul_le_mul_of_nonneg_right hB hw,
      mul_le_mul_of_nonneg_right ha' hw]
  by_contra! he
  linarith only [h, mul_le_mul_of_nonneg_right he (sq_nonneg (r-w)),
    mul_nonneg (show 0 ≤ B+1 by linarith) (sq_nonneg w),
    mul_lt_mul_of_pos_right h₀ (show 0 < r by linarith)]


private theorem cross_count (H : Arc V) (X : Finset V) (x y : V → ℝ) (r L w q : ℝ)
    (hw : w ≤ r) (hx : ∀ i ∈ X, L-w ≤ x i) (hy : ∀ i ∈ Xᶜ, L-w ≤ y i)
    (hport : ∑ p ∈ (univ.filter fun p : V × V => H p.1 p.2),
      max 0 (r+x p.1-L) * max 0 (r+y p.2-L) ≤ q) :
    (edges H X Xᶜ:ℝ) * (r-w)^2 ≤ q := by
  let A := (X ×ˢ Xᶜ).filter fun p => H p.1 p.2
  let F (p : V × V) := max 0 (r+x p.1-L) * max 0 (r+y p.2-L)
  have hle : (∑ _p ∈ A, (r-w)^2) ≤ ∑ p ∈ A, F p := by
    apply sum_le_sum
    intro p hp
    have h := mem_product.mp (mem_filter.mp hp).1
    rw [sq]
    unfold F
    exact mul_le_mul (le_max_of_le_right (by linarith only [hx p.1 h.1]))
      (le_max_of_le_right (by linarith only [hy p.2 h.2])) (sub_nonneg.mpr hw) (by positivity)
  rw [sum_const, nsmul_eq_mul] at hle
  apply hle.trans
  apply le_trans _ hport
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
    (fun p _ _ => by unfold F; positivity)

/-- Rounding block profiles with a cap on the overlap. See `thm:portCut`. -/
theorem portCut (V : Type) [Fintype V] (H : Arc V) (a B : ℕ)
    (ha : 1 ≤ a) (hn : Fintype.card V = 2*a) (hB : B ≤ a^2)
    (r L K P s t e q δ : ℝ) (hr : 1 ≤ r) (hL : 100*(a:ℝ)^4*r ≤ L)
    (hK : 0 ≤ K) (hP : P = a*L+K) (hs : 0 < s) (ht : 0 < t)
    (he : e ≤ s*t) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (htot : s+t+δ = 2*P) (hm : e+q+K-δ ≤ s*t)
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ L)
    (hcov : ∀ i, L-δ ≤ x i+y i)
    (hsx : s ≤ K + ∑ i, x i) (hty : t ≤ K + ∑ i, y i)
    (hbl : ∑ i, min (x i) (y i) * (max (x i) (y i) - 1) ≤ q)
    (hport : ∑ p ∈ (univ.filter fun p : V × V => H p.1 p.2),
      max 0 (r+x p.1-L) * max 0 (r+y p.2-L) ≤ q)
    (hscore : P^2 ≤ K + (B+1/2 : ℝ)*r^2 + P*(e/Real.sqrt (s*t))) :
    Bisects H B := by
  let D := (B+1/2:ℝ)*r^2
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hB' : (B:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast hB
  obtain ⟨hl,hd,hgap,hr'⟩ := constants ha' hB' hr hL
  have hl' : 0 < L := by linarith
  have hp : L ≤ P := by nlinarith
  obtain ⟨hq',hd',ha₁,ha₂⟩ := capDeficit P K s t e q δ D (by linarith) hs.le ht.le he
    hδ hq htot hm hscore (by positivity)
  have hδ' : L*δ ≤ 4*D := (mul_le_mul_of_nonneg_right hp hδ).trans hd'
  have hδ₀ : δ ≤ L/4 := by
    apply le_of_mul_le_mul_left _ hl'
    unfold D at hδ'
    linarith only [hδ',hd]
  let u := ∑ i, min (x i) (y i)
  obtain ⟨hu,hu',hlarge⟩ := minority hx hy hcov hbl hl hδ₀ (show u = _ from rfl)
  have hw : 8*(a:ℝ)^2*(δ+u) < r := by
    apply lt_of_mul_lt_mul_right _ hl'.le
    change 64*(a:ℝ)^2*D < _ at hgap
    linarith only [hgap, mul_le_mul_of_nonneg_left
      (show L*(δ+u) ≤ 8*D by linarith only [hu',hq',hδ']) (sq_nonneg (a:ℝ))]
  have hw' : δ+u ≤ r := by
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) ha') (add_nonneg hδ hu)
    linarith
  have hu₀ : u ≤ L/4 := by linarith
  let X := univ.filter fun i => y i ≤ x i
  have hx₁ : ∀ i, i ∉ X → x i ≤ y i := by
    intro i h
    exact (not_le.mp fun hi => h (mem_filter.mpr ⟨mem_univ _,hi⟩)).le
  have hy₁ : ∀ i, i ∈ X → y i ≤ x i := fun i h => (mem_filter.mp h).2
  have hsize := side_size a X x y hx hy hP hl' hd ha₁ hsx rfl hu₀ hx₁
  have hsize' := side_size a Xᶜ y x hy hx hP hl' hd ha₂ hty
    (show u = _ by simp [u, min_comm]) hu₀ (by simpa using hy₁)
  rw [card_compl] at hsize'
  refine ⟨X, by omega, ?_⟩
  have hc := cross_count H X x y r L (δ+u) q hw'
    (fun i hi => by simpa only [max_eq_left (hy₁ i hi)] using hlarge i)
    (fun i hi => by simpa only [max_eq_right (hx₁ i (mem_compl.mp hi))] using hlarge i)
    hport
  have hfinal := budget ha' (Nat.cast_nonneg _) hB' hr (add_nonneg hδ hu) hw (hc.trans hq')
  have : edges H X Xᶜ < B+1 := by exact_mod_cast hfinal
  omega

end DisjointDensity
