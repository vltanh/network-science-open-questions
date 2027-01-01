module

public import CliqueSubdivisions.HistogramProduct

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Histogram

private lemma atom_affinity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasSum (fun k => Real.sqrt (poissonAtom a k * poissonAtom b k))
      (Real.exp (-((Real.sqrt a - Real.sqrt b)^2)/2)) := by
  let r := Real.sqrt a * Real.sqrt b
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : r^2 = a*b := by unfold r; rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have he := (atom_sum r).mul_left (Real.exp (-((Real.sqrt a - Real.sqrt b)^2)/2))
  rw [mul_one] at he
  apply he.congr_fun
  intro k
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le
    (atom_nonneg hr k))).mp
  rw [Real.sq_sqrt (mul_nonneg (atom_nonneg ha _) (atom_nonneg hb _))]
  have h₁ : Real.exp (-((Real.sqrt a - Real.sqrt b)^2)/2) * Real.exp (-r) =
      Real.exp (-(a+b)/2) := by
    rw [← Real.exp_add]
    congr 1
    unfold r
    linarith only [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h₂ : Real.exp (-(a+b)/2)^2 = Real.exp (-a) * Real.exp (-b) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold poissonAtom
  conv_rhs =>
    rw [← mul_div_assoc, ← mul_assoc, h₁, div_pow, mul_pow, h₂, ← pow_mul, Nat.mul_comm,
      pow_mul, hs, mul_pow]
  ring

lemma vector_affinity {R : ℕ} {a b : Fin R → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    HasSum (fun y => Real.sqrt (poissonVector a y * poissonVector b y))
      (Real.exp (-(∑ i, (Real.sqrt (a i) - Real.sqrt (b i))^2)/2)) := by
  have h := product_sum (fun i k => Real.sqrt (poissonAtom (a i) k * poissonAtom (b i) k))
    (fun i => Real.exp (-((Real.sqrt (a i) - Real.sqrt (b i))^2)/2))
    (fun i => atom_affinity (ha i) (hb i))
  simp only [← Real.exp_sum, div_eq_mul_inv, ← sum_mul, sum_neg_distrib] at h
  rw [div_eq_mul_inv]
  apply h.congr_fun
  intro y
  rw [poissonVector, poissonVector, ← prod_mul_distrib, Real.sqrt_prod]
  exact fun i _ => mul_nonneg (atom_nonneg (ha i) _) (atom_nonneg (hb i) _)

private lemma partial_bound {Ω : Type} {g : Ω → ℝ} {A : ℝ}
    (hs : HasSum g A) (hn : ∀ y, 0 ≤ g y) (s : Finset Ω) :
    ∑ y ∈ s, g y ≤ A :=
  (hs.summable.sum_le_tsum s (fun y _ => hn y)).trans_eq hs.tsum_eq

lemma variation_affinity {Ω : Type} {p q : Ω → ℝ} {d : ℝ}
    (hp : HasSum p 1) (hq : HasSum q 1) (hp₀ : ∀ y, 0 ≤ p y) (hq₀ : ∀ y, 0 ≤ q y)
    (hd : 0 ≤ d) (h : HasSum (fun y => Real.sqrt (p y * q y)) (Real.exp (-d/2))) :
    variation p q ≤ Real.sqrt d := by
  let f := fun y => |Real.sqrt (p y) - Real.sqrt (q y)|
  let g := fun y => Real.sqrt (p y) + Real.sqrt (q y)
  have hf : HasSum (fun y => f y ^ 2) (1+1-2*Real.exp (-d/2)) := by
    apply ((hp.add hq).sub (h.mul_left 2)).congr_fun
    intro y
    rw [Real.sqrt_mul (hp₀ y)]
    unfold f
    rw [sq_abs, sub_sq, Real.sq_sqrt (hp₀ y), Real.sq_sqrt (hq₀ y)]
    ring
  have hg : HasSum (fun y => g y ^ 2) (1+1+2*Real.exp (-d/2)) := by
    apply ((hp.add hq).add (h.mul_left 2)).congr_fun
    intro y
    rw [Real.sqrt_mul (hp₀ y)]
    unfold g
    rw [add_sq, Real.sq_sqrt (hp₀ y), Real.sq_sqrt (hq₀ y)]
    ring
  have hfg (y : Ω) : |p y - q y| = f y * g y := by
    have hm : p y - q y = (Real.sqrt (p y) - Real.sqrt (q y)) * g y := by
      unfold g
      nlinarith only [Real.sq_sqrt (hp₀ y), Real.sq_sqrt (hq₀ y)]
    rw [hm, abs_mul, abs_of_nonneg (show 0 ≤ g y by unfold g; positivity)]
  unfold variation
  rw [div_le_iff₀ (show (0:ℝ)<2 by norm_num)]
  apply (hp.summable.sub hq.summable).abs.tsum_le_of_sum_le
  intro s
  simp only [hfg]
  have h₁ : ∑ y ∈ s, f y ^ 2 ≤ d :=
    (partial_bound hf (fun _ => sq_nonneg _) s).trans
      (by linarith only [Real.add_one_le_exp (-d/2)])
  have h₂ : ∑ y ∈ s, g y ^ 2 ≤ 4 :=
    (partial_bound hg (fun _ => sq_nonneg _) s).trans
      (by linarith only [Real.exp_le_one_iff.mpr (show -d/2 ≤ 0 by linarith)])
  have hn : 0 ≤ ∑ y ∈ s, f y * g y := sum_nonneg fun y _ =>
    mul_nonneg (abs_nonneg _) (by unfold g; positivity)
  apply (sq_le_sq₀ hn (by positivity)).mp
  refine (sum_mul_sq_le_sq_mul_sq s f g).trans ?_
  rw [mul_pow, Real.sq_sqrt hd]
  exact mul_le_mul h₁ (by norm_num; exact h₂) (sum_nonneg fun _ _ => sq_nonneg _) hd

end Histogram

theorem poisson_affinity (R : ℕ) (a b : Fin R → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let d := ∑ i, (Real.sqrt (a i) - Real.sqrt (b i))^2
    HasSum (fun y => Real.sqrt (poissonVector a y * poissonVector b y)) (Real.exp (-d/2)) ∧
      variation (poissonVector a) (poissonVector b) ≤ Real.sqrt d := by
  have h := Histogram.vector_affinity ha hb
  exact ⟨h, Histogram.variation_affinity (Histogram.vector_sum a) (Histogram.vector_sum b)
    (Histogram.vector_nonneg ha) (Histogram.vector_nonneg hb)
    (sum_nonneg fun _ _ => sq_nonneg _) h⟩

end

end CliqueSubdivisions
