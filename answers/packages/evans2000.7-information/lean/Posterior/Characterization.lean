module

public import Posterior.Rectangles

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Posterior

variable {V : Type}

open Filter Topology

private def atom {Y : Type} (y z : Y) : ℝ := if y = z then 1 else 0

private theorem integrate_atom {Y : Type} [Fintype Y] (y : Y) (f : Y → ℝ) :
    ∑ z, atom y z * f z = f y := by
  simp [atom, ite_mul]

/-- Characterize comparison with every less dependent channel in supermodular order. See `thm:exact`. -/
theorem exactCriterion {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p : X → Y → ℝ) (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) :
    (∀ x, submodular (score a p x)) ↔
    (∀ q : X → Y → ℝ, (∀ x y, 0 < q x y) → dominates p q → info a p ≤ info a q) := by
  constructor
  · exact fun hs q hq hd ↦ comparison a p q ha hp hq hd hs
  intro h x y z
  let l := y ⊓ z
  let r := y ⊔ z
  let q (t : ℝ) (j : X) (s : Y) := p j s +
    (if j = x then t else 0) * (atom y s + atom z s - atom l s - atom r s)
  have base : q 0 = p := by funext i s; simp [q]
  have cont (i : X) (s : Y) : Continuous (fun t ↦ q t i s) := by
    unfold q
    by_cases hi : i = x <;> simp [hi] <;> fun_prop
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i s, 0 < q t i s := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun s ↦ ?_
    exact continuousAt_const.eventually_lt (cont i s).continuousAt (by simpa [base] using hp i s)
  have test (t : ℝ) (i : X) (f : Y → ℝ) :
      ∑ s, q t i s * f s = ∑ s, p i s * f s +
      (if i = x then t else 0) * (f y + f z - f l - f r) := by
    simp only [q, add_mul, mul_assoc, sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      integrate_atom]
  have dir (t : ℝ) (ht : 0 < t) : dominates p (q t) := by
    intro i f hf
    rw [test]
    apply le_add_of_nonneg_right
    refine mul_nonneg (by split <;> positivity) ?_
    unfold l r
    linarith [hf y z]
  have cs (s : Y) : ContinuousAt (fun t ↦ score a (q t) x s) 0 := by
    unfold score
    have cout : Continuous (fun t ↦ output a (q t) s) :=
      continuous_finsetSum univ fun i _ ↦ continuous_const.mul (cont i s)
    exact ((cont x s).continuousAt.log (by rw [base]; exact (hp x s).ne')).sub
      (cout.continuousAt.log (by rw [base]; exact (output_pos ha hp s).ne'))
  by_contra! hn
  have bad := ((cs y).add (cs z)).eventually_lt ((cs l).add (cs r))
      (by simpa only [Pi.add_apply, base] using hn)
  obtain ⟨l', r', ⟨hl, hr⟩, hall⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {t | (∀ i s, 0 < q t i s) ∧ score a (q t) x y + score a (q t) x z <
      score a (q t) x l + score a (q t) x r} ∈ 𝓝 (0 : ℝ) from near.and bad)
  obtain ⟨t, ht, htr⟩ := exists_between hr
  obtain ⟨htq, hbad⟩ := hall (show t ∈ Set.Ioo l' r' from ⟨hl.trans ht, htr⟩)
  have order := (properScore a (q t) p ha htq hp).trans (h _ htq (dir t ht))
  let F := score a (q t)
  have e : info a (q t) = average a p F +
      a x * (t * (F x y + F x z - F x l - F x r)) := by
    change average a (q t) F = _
    simp only [average, test, mul_add, sum_add_distrib]
    simp [ite_mul, mul_ite]
  rw [e] at order
  have neg : F x y + F x z - F x l - F x r < 0 := by unfold F; linarith
  exact (not_lt_of_ge order) (add_lt_of_neg_right _
    (mul_neg_of_pos_of_neg (ha x) (mul_neg_of_pos_of_neg ht neg)))

end Posterior
