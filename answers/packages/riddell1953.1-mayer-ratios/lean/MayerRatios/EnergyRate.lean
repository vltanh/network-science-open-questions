module

public import MayerRatios.FlowPoint

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ} {H A y t T : ℝ}

lemma added_repulsive (hf : Repulsive f) (hg : Repulsive g) (hle : f ≤ g)
    (hH : 0 < H) (hm : mass g - mass f = H) :
    Repulsive (g-f) ∧ mass (g-f) = H := by
  have hh : mass (g-f) = H := (integral_sub hg.integrable hf.integrable).trans hm
  exact ⟨⟨hg.meas.sub hf.meas, hg.integrable.sub hf.integrable, fun x => sub_nonneg.mpr (hle x),
    fun x => (sub_le_self _ (hf.nonneg _)).trans (hg.le_one x),
    fun x => by simp only [Pi.sub_apply, hg.even, hf.even], hH.trans_eq hh.symm⟩,hh⟩

def lostRate (p : ℝ → ℕ → ℝ) (H A t : ℝ) (n : ℕ) :=
  H * join (p t) n - (deriv (fun s => p s n) t + H*A*weighted (p t) n)

def hitLoss (f h : Space d → ℝ) (k : ℕ) := mass h * raw f k - impact f h k

lemma hit_nonneg (hf : Repulsive f) (hh : Repulsive h) (k : ℕ) :
    0 ≤ hitLoss f h k :=
  sub_nonneg.mpr (impact_bounds hf hh.meas hh.integrable hh.nonneg hh.le_one k).2.1

lemma lost_eq (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g) (hle : f ≤ g)
    (hH : 0 < H) (hm : mass g - mass f = H) (ht : t ∈ Set.Ioo (0:ℝ) 1) (A y : ℝ) (n : ℕ) :
    lostRate (parcel f g H A y) H A t (n+1) =
      (n+2:ℝ)/2 * convolution (hitLoss (blend f g t) (g-f)) (raw (blend f g t)) n *
        curve H A y t ^ (n+1+1) := by
  let F := blend f g t
  obtain ⟨hh,hδ⟩ := added_repulsive hf hg hle hH hm
  have hu := blend_repulsive hf hg hle (Set.Ioo_subset_Icc_self ht)
  have hs (x) (hx : F x = 0) : (g-f) x = 0 := by
    have h := (add_eq_zero_iff_of_nonneg (hf.nonneg x) (mul_nonneg ht.1.le (hh.nonneg x))).mp hx
    exact (mul_eq_zero.mp h.2).resolve_left ht.1.ne'
  have hb := (derivative_integral hf hg hle n).2 t ht
  rw [pivot_integral hd hu hh.meas hh.integrable hh.nonneg hh.even hs n] at hb
  let a := (n+2:ℝ)/2 * convolution (impact F (g-f)) (raw F) n
  have ha : HasDerivAt (fun s => raw (blend f g s) (n+1)) a t := by
    refine hb.congr_deriv ?_
    change _ / _ * (_ * convolution (impact F (g-f)) (raw F) n) = _
    unfold a
    field_simp
  have hc : HasDerivAt (fun s => parcel f g H A y s (n+1))
      (a * curve H A y t ^ (n+1+1) - H*A*weighted (parcel f g H A y t) (n+1)) t := by
    convert ha.mul (curve_d H A y t (n+1)) using 1
    · rfl
    unfold weighted parcel
    ring
  have he : convolution (hitLoss F (g-f)) (raw F) n =
      H * convolution (raw F) (raw F) n - convolution (impact F (g-f)) (raw F) n := by
    simp only [convolution,hitLoss,hδ,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  have hj : join (parcel f g H A y t) (n+1) =
      (n+2:ℝ)/2 * convolution (raw F) (raw F) n * curve H A y t ^ (n+1+1) :=
    join_tilt _ _ _
  rw [lostRate,hc.deriv,sub_add_cancel,hj,he]
  unfold a
  ring

end
end MayerRatios.Variation
