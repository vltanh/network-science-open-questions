module

public import Entrance.Converse

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Marking

variable {s L : ℝ} {f g : ℝ → ℝ} {z w : ℕ → ℝ}

def bernoulli (s x : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(s*x)) * f t + (1-Real.exp (-(s*x))) * f (x+t)

theorem inserted (s : ℝ) (f : ℝ → ℝ) (z : ℕ → ℝ) {S : Finset ℕ} {i : ℕ} (hi : i ∉ S) :
    finiteMark s f z (insert i S) = finiteMark s (bernoulli s (z i) f) z S := by
  have hn : ∀ A ∈ S.powerset, i ∉ A := fun _ ha => notMem_mono (mem_powerset.mp ha) hi
  have hd : Disjoint S.powerset (S.powerset.image (insert i)) := by
    apply Finset.disjoint_left.mpr
    intro A hA hA'
    obtain ⟨B, _, rfl⟩ := mem_image.mp hA'
    exact hn _ hA (mem_insert_self _ _)
  have hj : Set.InjOn (insert i) (S.powerset : Set (Finset ℕ)) := by
    intro A hA B hB he
    have hh := congrArg (fun C : Finset ℕ => C.erase i) he
    simpa only [erase_insert (hn A hA), erase_insert (hn B hB)] using hh
  rw [finiteMark, finiteMark, powerset_insert, sum_union hd, sum_image hj, ← sum_add_distrib]
  apply sum_congr rfl
  intro A hA
  rw [insert_sdiff_of_notMem _ (hn A hA), prod_insert (notMem_sdiff_of_notMem_left hi),
    prod_insert (hn A hA), insert_sdiff_insert, sdiff_insert_of_notMem hi,
    sum_insert (hn A hA), bernoulli]
  ring

theorem inserted_zero (s : ℝ) (f : ℝ → ℝ) (z : ℕ → ℝ) {S : Finset ℕ} {i : ℕ}
    (hi : i ∉ S) (h0 : z i = 0) : finiteMark s f z (insert i S) = finiteMark s f z S := by
  rw [inserted s f z hi, h0]
  rw [show bernoulli s 0 f = f by funext t; simp [bernoulli]]

private theorem convex_bound {p a b C : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : |a| ≤ C) (hb : |b| ≤ C) : |p*a+(1-p)*b| ≤ C := by
  refine (abs_add_le _ _).trans ?_
  have hn := sub_nonneg.mpr hp'
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hn]
  linarith only [mul_le_mul_of_nonneg_left ha hp, mul_le_mul_of_nonneg_left hb hn]

private theorem joint {x a b C : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (ha : |f a - g b| ≤ C) (hb : |f (x+a) - g (x+b)| ≤ C) :
    |bernoulli s x f a - bernoulli s x g b| ≤ C := by
  have hp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hx))
  have h := convex_bound (Real.exp_pos _).le hp ha hb
  convert h using 2
  unfold bernoulli
  ring

theorem contraction {C : ℝ} (hs : 0 < s) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ t, |f t - g t| ≤ C) (S : Finset ℕ) :
    |finiteMark s f z S - finiteMark s g z S| ≤ C := by
  induction S using Finset.induction_on generalizing f g with
  | empty => simpa [finiteMark] using h 0
  | @insert i S hi ih =>
    rw [inserted _ _ _ hi, inserted _ _ _ hi]
    exact ih (fun _ => joint hs (hz i) (h _) (h _))

theorem bounded {C : ℝ} (hs : 0 < s) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ t, |f t| ≤ C) (S : Finset ℕ) : |finiteMark s f z S| ≤ C := by
  have hh := contraction (g := fun _ => 0) hs hz (fun t => by simpa using h t) S
  simpa [finiteMark] using hh

private theorem exp_slope {x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |Real.exp (-(s*x)) - Real.exp (-(s*y))| ≤ s * |x-y| := by
  have hd := sub_nonneg.mpr hxy
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hx))
  have hp := mul_nonneg hs.le hd
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy hs.le))
  rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonpos (sub_nonpos.mpr hxy)]
  have hm := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (s*(y-x)))
    (Real.exp_pos (-(s*x))).le
  rw [← Real.exp_add, show -(s*x) + -(s*(y-x)) = -(s*y) by ring] at hm
  linarith only [hm, mul_le_mul_of_nonneg_right h hp]

private theorem exp_diff {x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-(s*x)) - Real.exp (-(s*y))| ≤ s * |x-y| := by
  rcases le_total x y with h | h
  · exact exp_slope hs hx h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact exp_slope hs hy h

theorem bernoulli_diff {x y : ℝ} (hs : 0 < s)
    (hf : ∀ a b, |f a - f b| ≤ L * |a-b|) (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) :
    |bernoulli s x f t - bernoulli s y f t| ≤ s * L * (|x-y| * (x+y)) := by
  have ha : 0 ≤ 1 - Real.exp (-(s*x)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hx)))
  have hb : 1 - Real.exp (-(s*x)) ≤ s*x := by linarith [Real.one_sub_le_exp_neg (s*x)]
  have h1 : |f (x+t) - f (y+t)| ≤ L * |x-y| := by simpa using hf (x+t) (y+t)
  have h2 : |f t - f (y+t)| ≤ L * y := by
    simpa [show t - (y+t) = -y by ring, abs_of_nonneg hy] using hf t (y+t)
  rw [show bernoulli s x f t - bernoulli s y f t =
      (1 - Real.exp (-(s*x))) * (f (x+t) - f (y+t)) +
      (Real.exp (-(s*x)) - Real.exp (-(s*y))) * (f t - f (y+t)) by
        unfold bernoulli; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha]
  linarith only [mul_le_mul hb h1 (abs_nonneg _) (mul_nonneg hs.le hx),
    mul_le_mul (exp_diff hs hx hy) h2 (abs_nonneg _) (mul_nonneg hs.le (abs_nonneg _))]

theorem finite_diff (hs : 0 < s) (hf : ∀ a b, |f a - f b| ≤ L * |a-b|)
    (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i) (S : Finset ℕ) :
    |finiteMark s f z S - finiteMark s f w S| ≤ s * L *
      (∑ i ∈ S, |z i - w i| * (z i+w i)) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [finiteMark]
  | @insert i S hi ih =>
    rw [inserted _ _ _ hi, inserted _ _ _ hi, sum_insert hi, mul_add]
    refine (abs_sub_le _ (finiteMark s (bernoulli s (w i) f) z S) _).trans ?_
    apply add_le_add (contraction hs hz (bernoulli_diff hs hf (hz i) (hw i)) S)
    apply ih
    intro a b
    apply joint hs (hw i) (hf a b)
    simpa using hf (w i+a) (w i+b)

end Marking

end Entrance
