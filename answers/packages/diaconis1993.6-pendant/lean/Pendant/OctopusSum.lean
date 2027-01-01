module

public import Pendant.OctopusOverlap

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant.Octopus

variable {V : Type} [Fintype V]

/-- Integration with respect to a signed measure on the sites. -/
def weight (c g : V → ℝ) := ∑ i, c i * g i

lemma weight_congr (c : V → ℝ) {g h : V → ℝ} (e : ∀ i, g i = h i) :
    weight c g = weight c h := by rw [funext e]

lemma weight_add (c g h : V → ℝ) :
    weight c (fun i => g i + h i) = weight c g + weight c h := by
  simp only [weight, mul_add, sum_add_distrib]

lemma weight_sub (c g h : V → ℝ) :
    weight c (fun i => g i - h i) = weight c g - weight c h := by
  simp only [weight, mul_sub, sum_sub_distrib]

lemma weight_mul_left (c : V → ℝ) (z : ℝ) (g : V → ℝ) :
    weight c (fun i => z * g i) = z * weight c g := by
  unfold weight
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma weight_mul_right (c : V → ℝ) (z : ℝ) (g : V → ℝ) :
    weight c (fun i => g i * z) = weight c g * z := by
  simp only [weight, sum_mul, mul_assoc]

lemma weight_const {c : V → ℝ} (hc : ∑ i, c i = 0) (z : ℝ) :
    weight c (fun _ => z) = 0 := by rw [weight, ← sum_mul, hc, zero_mul]

lemma weight_nonpos {c g : V → ℝ} (hc : ∀ i, 0 ≤ c i) (hg : ∀ i, g i ≤ 0) :
    weight c g ≤ 0 :=
  sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i) (hg i)

lemma weight_comm (c : V → ℝ) (g : V → V → ℝ) :
    weight c (fun i => weight c (fun j => g i j)) =
    weight c (fun j => weight c (fun i => g i j)) := by
  simp only [weight, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma weight_sum {α : Type} (c : V → ℝ) (s : Finset α) (g : V → α → ℝ) :
    weight c (fun i => ∑ a ∈ s, g i a) = ∑ a ∈ s, weight c (fun i => g i a) := by
  simp only [weight, mul_sum]
  rw [sum_comm]

/-- Sum over ordered quadruples, with the product of site weights. -/
def quad (c : V → ℝ) (g : V → V → V → V → ℝ) :=
  weight c fun i => weight c fun j => weight c fun k => weight c fun l => g i j k l

lemma quad_add (c : V → ℝ) (g h : V → V → V → V → ℝ) :
    quad c (fun i j k l => g i j k l + h i j k l) = quad c g + quad c h := by
  simp only [quad, weight_add]

lemma quad_mul (c : V → ℝ) (z : ℝ) (g : V → V → V → V → ℝ) :
    quad c (fun i j k l => z * g i j k l) = z * quad c g := by
  simp only [quad, weight_mul_left]

lemma quad_flip_left (c : V → ℝ) (g : V → V → V → V → ℝ) :
    quad c (fun i j k l => g j i k l) = quad c g :=
  weight_comm c (fun i j => weight c fun k => weight c fun l => g j i k l)

lemma quad_flip_right (c : V → ℝ) (g : V → V → V → V → ℝ) :
    quad c (fun i j k l => g i j l k) = quad c g :=
  weight_congr c fun i => weight_congr c fun j => weight_comm c fun k l => g i j l k

variable [DecidableEq V]

lemma quad_cross_nonneg (r : ℕ) (f : Finset V → ℝ) (c : V → ℝ) :
    0 ≤ quad c (cross r f) := by
  simp only [quad, cross, bracket, weight_sum]
  apply sum_nonneg
  intro A _
  simp only [weight_mul_left, weight_mul_right]
  exact mul_self_nonneg _

lemma weight_select (c : V → ℝ) (i : V) (z : ℝ) :
    weight c (fun j => if i = j then z else 0) = c i * z := by
  simp [weight, mul_ite]

/-- Signed energy with both orientations of each edge. -/
def signedEnergy (r : ℕ) (f : Finset V → ℝ) (c : V → ℝ) :=
  weight c fun i => weight c fun j => moveEnergy r f i j

lemma quad_share (r : ℕ) (f : Finset V → ℝ) {c : V → ℝ} (hc : ∑ i, c i = 0) :
    quad c (share r f) = -(∑ i, c i ^ 2) * signedEnergy r f c := by
  have h (i j : V) : weight c (fun k => weight c fun l => share r f i j k l) =
      c i * (weight c (fun l => moveEnergy r f i l) -
        weight c (fun l => moveEnergy r f j l)) := by
    rw [weight_comm]
    simp only [share, weight_select, weight_mul_left, weight_sub, weight_add, weight_const hc,
      zero_add]
  simp only [quad, h, weight_mul_left, weight_sub, weight_const hc, signedEnergy]
  simp only [weight, sq, neg_mul, zero_sub, mul_neg, sum_mul, sum_neg_distrib, mul_assoc]

/-- Product-of-differences identity for a measure of mass zero. -/
lemma quad_identity (r : ℕ) (f : Finset V → ℝ) {c : V → ℝ} (hc : ∑ i, c i = 0) :
    quad c (cross r f) =
      quad c (pairing r f) - 2 * (∑ i, c i ^ 2) * signedEnergy r f c := by
  have h : 2 * quad c (cross r f) = 2 * quad c (pairing r f) +
      (quad c (share r f) + quad c (share r f) +
        (quad c (share r f) + quad c (share r f))) := by
    rw [← quad_mul]
    have hflip : quad c (fun i j k l => share r f j i l k) = quad c (share r f) :=
      (quad_flip_left c (fun i j k l => share r f i j l k)).trans (quad_flip_right c (share r f))
    simp only [cross_decomp, quad_add, quad_mul, hflip, quad_flip_left c (share r f),
      quad_flip_right c (share r f)]
  rw [quad_share r f hc] at h
  linarith only [h]

end Pendant.Octopus
