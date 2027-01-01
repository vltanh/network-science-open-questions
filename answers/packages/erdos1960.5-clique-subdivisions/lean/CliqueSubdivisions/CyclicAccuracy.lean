module

public import CliqueSubdivisions.CyclicMass

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity Forest

variable {n m s : ℕ} {w z ε η : ℝ}

/-- On a typical profile the saddle drift and core size have their first-order values. -/
structure Accurate (n m s : ℕ) (w z ε : ℝ) : Prop where
  central : Central z (radius w m)
  drift : |1-rootMean z (radius w m)-z/2| ≤ ε*z/32
  count : |(s:ℝ)-n*z^2/2| ≤ ε*n*z^2/32

lemma near_edges (hz : Small z) {S : EdgeSet n}
    (hp : nearProfile (coreSize S) (coreSurplus S) n z η) :
    |(size S:ℝ) - meanEdges n z| ≤ 2*η*n*z^2 := by
  obtain ⟨_,_,hη,hs,hu⟩ := hp
  have he : 2*(size S:ℝ) = 2*(coreSize S:ℝ) + coreSurplus S := by
    exact_mod_cast profile_eq S
  have hl : η*n*z^3 ≤ η*n*z^2 := by
    rw [pow_succ,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [hz.small])
  unfold meanEdges
  have hh : 0 ≤ η*n*z^2 := by positivity
  exact abs_le.mpr ⟨by linarith only [he,hl,hh,(abs_le.mp hs).1,(abs_le.mp hu).1],
    by linarith only [he,hl,hh,(abs_le.mp hs).2,(abs_le.mp hu).2]⟩

lemma edge_interval (hz : Small z) (hw : 0 < w)
    (hc : parameter z = n*w) :
    n*z^2/2 - n*z^3/2 ≤ meanEdges n z ∧ meanEdges n z ≤ n*z^2/2 := by
  have h := mean_edges_eq hz hc
  have hne : 0 ≤ meanEdges n z := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*w)
    rw [h]
    exact sq_nonneg _
  have hm : meanEdges n z ≤ n*z^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right hz.one hne,
      congrArg (· * meanEdges n z) hc,congrArg ((n:ℝ) * ·) h]
  have hz' := hz.pos
  refine ⟨?_,hm⟩
  have hc' : parameter z ≤ 1+z :=
    by linarith only [hz.upper,hz']
  linarith only [mul_le_mul_of_nonneg_right hc' hne,
    congrArg (· * meanEdges n z) hc,congrArg ((n:ℝ) * ·) h,mul_le_mul_of_nonneg_left hm hz'.le]

lemma radius_close (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    {S : EdgeSet n} (hp : nearProfile (coreSize S) (coreSurplus S) n z η) :
    |radius w (size S) - z| ≤ 8*η*z := by
  have hm := near_edges hz hp
  have hx : 0 ≤ radius w (size S) := sqrt_nonneg _
  have he : (radius w (size S)-z)*(radius w (size S)+z) =
      2*w*((size S:ℝ)-meanEdges n z) := by
    linarith only [radius_sq hw (size S),mean_edges_eq hz hc]
  have hz' := hz.pos
  have hη := hp.2.2.1
  apply le_of_mul_le_mul_right _ hz'
  calc
    _ ≤ |radius w (size S)-z| * |radius w (size S)+z| := by
      gcongr
      exact le_trans (le_add_of_nonneg_left hx) (le_abs_self _)
    _ = 2*w*|(size S:ℝ)-meanEdges n z| := by
      rw [← abs_mul,he,abs_mul,abs_of_pos (show 0 < 2*w by positivity)]
    _ ≤ _ := by
      have h₂ : (n:ℝ)*w ≤ 2 := hc.symm.le.trans hz.two
      linarith only [mul_le_mul_of_nonneg_left hm hw.le,mul_le_mul_of_nonneg_right h₂
        (show 0 ≤ η*z^2 by positivity)]

lemma accurate_of_near (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hε : ε ≤ 1) (hζ : z ≤ ε/2048) (hη : η ≤ ε/2048)
    {S : EdgeSet n} (hp : nearProfile (coreSize S) (coreSurplus S) n z η) :
    Accurate n (size S) (coreSize S) w z ε := by
  have hn := hz.pos
  have he := radius_close hz hw hc hp
  have hx : Central z (radius w (size S)) := by
    have ht := mul_le_mul_of_nonneg_right (show η ≤ 1/2048 by linarith only [hη,hε]) hn.le
    exact ⟨by linarith only [ht,(abs_le.mp he).1,hn],
      by linarith only [ht,(abs_le.mp he).2,hn]⟩
  refine ⟨hx,?_,?_⟩
  · have hh := root_difference hz hx
    rw [parameter_eq hn] at hh
    have ha := mul_le_mul_of_nonneg_right hη hn.le
    have hb := mul_le_mul_of_nonneg_right hζ hn.le
    have hεz := mul_pos (by linarith only [hζ,hn] : 0 < ε) hn
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).2,parameter_upper hn,he,ha,hb,hεz],
      by linarith only [(abs_le.mp hh).1,hz.lower,he,ha,hεz]⟩
  have hh := near_edges hz hp
  have ht : (coreSize S:ℝ) ≤ size S := by
    have := profile_eq S
    exact_mod_cast (show coreSize S ≤ size S by omega)
  have ha := mul_le_mul_of_nonneg_right hη (show 0 ≤ n*z^2 by positivity)
  have hb := mul_le_mul_of_nonneg_right hζ (show 0 ≤ n*z^2 by positivity)
  obtain ⟨hm,hm'⟩ := edge_interval hz hw hc
  apply abs_le.mpr
  constructor
  · unfold meanEdges at hm
    linarith only [hm,(mean_sizes hz n).2,(abs_le.mp hp.2.2.2.1).1,ha,hb,
      mul_nonneg (by linarith only [hζ,hn] : 0 ≤ ε) (show 0 ≤ n*z^2 by positivity)]
  linarith only [ht,hm',(abs_le.mp hh).2,ha,
    mul_nonneg (by linarith only [hζ,hn] : 0 ≤ ε) (show 0 ≤ n*z^2 by positivity)]

lemma atom_exp {l h : ℝ} (hl : 0 ≤ l) (hh : |h| ≤ 1) (t : ℕ) :
    poissonAtom l t ≤ exp (l*h^2 - h*(t-l)) := by
  have hu : l*(exp h-1)-h*t ≤ l*h^2 - h*(t-l) := by
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hh)).2
    linarith only [mul_le_mul_of_nonneg_left he hl]
  have hi : poissonAtom l t =
      exp (l*(exp h-1)-h*t)*poissonAtom (l*exp h) t := by
    rw [poissonAtom,poissonAtom,mul_pow,← exp_natCast_mul]
    rw [show l*(exp h-1)-h*t = -l - (-(l*exp h)) - t*h by ring, exp_sub,exp_sub]
    field_simp
  rw [hi]
  exact (mul_le_of_le_one_right (exp_pos _).le (atom_one (by positivity) _)).trans
    (exp_le_exp.mpr hu)

lemma drift_gap (hz : 0 < z) (he : 0 < ε) (hε : ε ≤ 1)
    {N y : ℝ} (hN : 0 ≤ N) (hN' : ε*(n*z) < |N-n*z|)
    (hy : |1-y-z/2| ≤ ε*z/32)
    (hs : |(s:ℝ)-n*z^2/2| ≤ ε*n*z^2/32) :
    ε*z/8*(N+n*z) ≤ |N*(1-y)-s| := by
  have h : ε*(N+n*z) ≤ 3*|N-n*z| := by
    linarith only [hN',mul_le_mul_of_nonneg_left (le_abs_self (N-n*z)) he.le,
      mul_le_of_le_one_left (abs_nonneg (N-n*z)) hε]
  have h₂ := mul_le_mul_of_nonneg_right h hz.le
  rcases le_total (n*z) N with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h₂
    apply le_trans _ (le_abs_self _)
    linarith only [h₂,mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hN,(abs_le.mp hs).2,
      mul_nonneg (mul_pos he hz).le (add_nonneg hN (by positivity : 0 ≤ n*z))]
  rw [abs_of_nonpos (sub_nonpos.mpr hh)] at h₂
  apply le_trans _ (neg_le_abs _)
  linarith only [h₂,mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hN,(abs_le.mp hs).1,
    mul_nonneg (mul_pos he hz).le (add_nonneg hN (by positivity : 0 ≤ n*z))]

lemma two_sided_atom (hz : Small z) (he : 0 < ε) (hε : ε ≤ 1)
    {N l : ℝ} {t : ℕ} (hl : 0 ≤ l) (hl' : l ≤ N)
    (h : ε*z/8*(N+n*z) ≤ |(t:ℝ)-l|) :
    poissonAtom l t ≤ exp (-(ε^2/128)*(n*z^3)) := by
  have hz' := hz.pos
  let a := ε*z/16
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a
    linarith only [mul_le_of_le_one_left hz'.le hε,hz.small]
  have ht := mul_le_mul_of_nonneg_left h ha.le
  have hh := mul_le_mul_of_nonneg_right hl' (sq_nonneg a)
  have hn : 0 ≤ N*a^2 := mul_nonneg (hl.trans hl') (sq_nonneg _)
  rcases le_total l (t:ℝ) with htl|htl
  · rw [abs_of_nonneg (sub_nonneg.mpr htl)] at ht
    refine (atom_exp hl (h := a) (by rw [abs_of_pos ha]; exact ha') _).trans (exp_le_exp.mpr ?_)
    unfold a at *
    linarith only [ht,hh,hn]
  rw [abs_of_nonpos (sub_nonpos.mpr htl)] at ht
  refine (atom_exp hl (h := -a) (by rw [abs_neg,abs_of_pos ha]; exact ha') _).trans
    (exp_le_exp.mpr ?_)
  unfold a at *
  linarith only [ht,hh,hn]

lemma atypical_mass (hn : 0 < n) (hw : 0 < w) (hz : Small z)
    (hc : parameter z = n*w) (he : 0 < ε) (hε : ε ≤ 1) {t : ℕ}
    (hs : s ≤ n) (ht : t ≤ n-s)
    (h : Accurate n m s w z ε) (hd : ε*(n*z) < |((s:ℝ)+t) - n*z|) :
    (n.choose s:ℝ) * ((↑((n-s).choose t):ℝ) * layer n m w (radius w m) s t) ≤
      18*exp 3*n * exp (-(ε^2/128)*(n*z^3)) := by
  have hh := drift_gap hz.pos he hε (by positivity) hd h.drift h.count
  let y := rootMean z (radius w m)
  have hy : 0 < y := root_pos hz _
  have hy' : y ≤ 1 := root_upper hz (central_lower hz h.central)
  have hh' : ((s:ℝ)+t)*(1-y)-s = (t:ℝ)-((s:ℝ)+t)*y := by ring
  rw [hh'] at hh
  exact (layer_control hn hw hz hc h.central (radius_sq hw m) hs ht).trans
    (mul_le_mul_of_nonneg_left (two_sided_atom hz he hε (by positivity)
      (mul_le_of_le_one_right (by positivity) hy') hh) (by positivity))

end

end CliqueSubdivisions.Cyclic
