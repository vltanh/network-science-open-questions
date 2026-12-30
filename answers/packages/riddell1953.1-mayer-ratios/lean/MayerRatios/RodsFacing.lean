module

public import MayerRatios.RodsConvexDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Triples

variable {τ : Measure ℝ} {x h d : ℝ}

lemma excluded (ht : Thresholds 1 τ) {r : ℝ} (hr : r < 1) : allowed τ r = 0 := by
  have he : τ (Set.Iic r) = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [ht.bounds] with t h
    exact not_le.mpr (hr.trans_le h.1)
  simp [allowed,Measure.real,he]

lemma free (ht : Thresholds 1 τ) {r : ℝ} (hr : 2 ≤ r) : allowed τ r = 1 := by
  have := ht.law
  have he : τ (Set.Iic r) = 1 := by
    apply (mem_ae_iff_prob_eq_one measurableSet_Iic).mp
    filter_upwards [ht.bounds] with t h
    exact h.2.trans (by simpa using hr)
  simp [allowed,Measure.real,he]

lemma triple {u v w : ℝ} (hu : allowed τ |u-v| = 0)
    (hv : allowed τ |v-w| = 0) (a b c : ℝ) (z : ℂ) (R : Sites) :
    evaluate τ z ((u,a)::(v,b)::(w,c)::R) =
      evaluate τ z R + (a:ℂ)*z*evaluate τ z (R.map (attenuate τ u)) +
        (b:ℂ)*z*evaluate τ z (R.map (attenuate τ v)) +
        (c:ℂ)*z*evaluate τ z (R.map (attenuate τ w)) +
        (a:ℂ)*(c:ℂ)*(allowed τ |u-w|:ℂ)*z^2 *
          evaluate τ z ((R.map (attenuate τ u)).map (attenuate τ w)) := by
  simp only [evaluate,List.map_cons,attenuate,hu,hv,mul_zero,Complex.ofReal_zero,
    zero_mul,add_zero,Complex.ofReal_mul]
  ring

/-- Group the left triple by its innermost occupied position when the outer site
is independent of the right-hand sites. -/
lemma left_value (ht : Thresholds 1 τ) (hh : 0 < h) (hw : h < 1)
    (hd : 1 ≤ d) (hl : d < 1+h) (t : ℝ) (z : ℂ) (R : Sites)
    (hr : R.map (attenuate τ (-d)) = R) :
    let a := allowed τ d
    let A := 1 + (t:ℂ)*z
    let B := (t:ℂ)^2 * (a:ℂ) * z
    let C := (t:ℂ)*z + (t:ℂ)^2 * (a:ℂ) * z^2
    evaluate τ z ((-d,t)::(-h,t^2*a)::(0,t)::R) =
      A*evaluate τ z R + B*evaluate τ z (R.map (attenuate τ (-h))) +
        C*evaluate τ z (R.map (attenuate τ 0)) := by
  have hu : allowed τ |-d-(-h)| = 0 := excluded ht (abs_lt.mpr (by constructor <;> linarith))
  have hv : allowed τ |-h-0| = 0 := excluded ht (abs_lt.mpr (by constructor <;> linarith))
  have he : |-d-0| = d := by rw [sub_zero,abs_neg,abs_of_pos (by linarith)]
  dsimp only
  rw [triple hu hv,he,hr,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

/-- Right-hand sites with additional weights on the inner and middle positions. -/
def right (x h d a t r s : ℝ) : Sites :=
  [(x,t*r),(x+h,t^2*a*s),(x+d,t)]

lemma right_value (ht : Thresholds 1 τ) (hh : 0 < h) (hw : h < 1)
    (hd : 1 ≤ d) (hl : d < 1+h) (t r s : ℝ) (z : ℂ) :
    let a := allowed τ d
    let A := 1 + (t:ℂ)*z
    let B := (t:ℂ)^2 * (a:ℂ) * z
    let C := (t:ℂ)*z + (t:ℂ)^2 * (a:ℂ) * z^2
    evaluate τ z (right x h d a t r s) = A + (s:ℂ)*B + (r:ℂ)*C := by
  have hu : allowed τ |x-(x+h)| = 0 := excluded ht (abs_lt.mpr (by constructor <;> linarith))
  have hv : allowed τ |x+h-(x+d)| = 0 := excluded ht (abs_lt.mpr (by constructor <;> linarith))
  have he : |x-(x+d)| = d := by rw [abs_of_neg (by linarith)]; ring
  dsimp only [right]
  rw [triple hu hv,he]
  simp only [List.map_nil,evaluate,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma outer (ht : Thresholds 1 τ) (hx : 1 ≤ x) (hh : 0 < h) (hd : 1 ≤ d) (a t : ℝ) :
    (right x h d a t 1 1).map (attenuate τ (-d)) = right x h d a t 1 1 := by
  have h₁ : allowed τ |-d-x| = 1 := free ht (by linarith [neg_le_abs (-d-x)])
  have h₂ : allowed τ |-d-(x+h)| = 1 := free ht (by linarith [neg_le_abs (-d-(x+h))])
  have h₃ : allowed τ |-d-(x+d)| = 1 := free ht (by linarith [neg_le_abs (-d-(x+d))])
  simp only [right,List.map_cons,List.map_nil,attenuate,h₁,h₂,h₃,mul_one]

lemma middle (ht : Thresholds 1 τ) (hx : 1 ≤ x) (hh : 0 < h) (hd : 1 ≤ d) (a t : ℝ) :
    (right x h d a t 1 1).map (attenuate τ (-h)) =
      right x h d a t (allowed τ (x+h)) (allowed τ (x+2*h)) := by
  have h₁ : |-h-x| = x+h := by rw [abs_of_neg (by linarith)]; ring
  have h₂ : |-h-(x+h)| = x+2*h := by rw [abs_of_neg (by linarith)]; ring
  have h₃ : allowed τ |-h-(x+d)| = 1 := free ht (by linarith [neg_le_abs (-h-(x+d))])
  simp only [right,List.map_cons,List.map_nil,attenuate,h₁,h₂,h₃,mul_one]

lemma inner (ht : Thresholds 1 τ) (hx : 1 ≤ x) (hh : 0 < h) (hd : 1 ≤ d) (a t : ℝ) :
    (right x h d a t 1 1).map (attenuate τ 0) =
      right x h d a t (allowed τ x) (allowed τ (x+h)) := by
  have h₁ : |0-x| = x := by rw [zero_sub,abs_neg,abs_of_pos (by linarith)]
  have h₂ : |0-(x+h)| = x+h := by rw [zero_sub,abs_neg,abs_of_pos (by linarith)]
  have h₃ : allowed τ |0-(x+d)| = 1 := free ht (by linarith [neg_le_abs (0-(x+d))])
  simp only [right,List.map_cons,List.map_nil,attenuate,h₁,h₂,h₃,mul_one]

end Triples

/-- Evaluating the two facing triples by the position of their innermost particle. -/
theorem facingValue {τ : Measure ℝ} (ht : Thresholds 1 τ)
    {x h d : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hw : h < 1)
    (hd : 1 ≤ d) (hl : d < 1+h) (t : ℝ) (z : ℂ) :
    let a := allowed τ d
    let A := 1 + (t:ℂ)*z
    let B := (t:ℂ)^2 * (a:ℂ) * z
    let C := (t:ℂ)*z + (t:ℂ)^2 * (a:ℂ) * z^2
    evaluate τ z (facing x h d a t) =
      A^2 + 2*A*(B+C) + (allowed τ (x+2*h):ℂ)*B^2 +
        2*(allowed τ (x+h):ℂ)*B*C + (allowed τ x:ℂ)*C^2 := by
  let a := allowed τ d
  have hR : facing x h d a t =
      (-d,t)::(-h,t^2*a)::(0,t)::Triples.right x h d a t 1 1 := by
    simp only [facing,Triples.right,mul_one]
  dsimp only
  rw [hR,Triples.left_value ht hh hw hd hl t z _ (Triples.outer ht hx hh hd a t),
    Triples.middle ht hx hh hd,Triples.inner ht hx hh hd]
  simp only [a,Triples.right_value ht hh hw hd hl,Complex.ofReal_one]
  ring

end
end MayerRatios.Rods
