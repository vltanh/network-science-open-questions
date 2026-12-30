module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Geometric

open scoped ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp (-(x:ℂ) * Complex.I)

def step (q x : ℝ) := (q:ℂ) * phase x

def series (m : ℕ) (q x : ℝ) := ∑ i ∈ range m, step q x ^ i

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

lemma phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  rw [phase,← Complex.ofReal_neg,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,phase,phase,← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg,phase_add]
  simp [phase,← Complex.exp_conj]

lemma step_pow (q x : ℝ) (i : ℕ) :
    step q x ^ i = ((q^i:ℝ):ℂ) * phase (i*x) := by
  rw [step,mul_pow,Complex.ofReal_pow,phase,phase,← Complex.exp_natCast_mul]
  push_cast
  congr 2
  ring

lemma pair_re (q x : ℝ) (i j : ℕ) :
    (step q x ^ i * conj (step q x ^ j)).re =
      q^i * q^j * Real.cos (((i:ℝ)-j)*x) := by
  rw [step_pow,step_pow,map_mul,Complex.conj_ofReal,
    mul_mul_mul_comm,← phase_sub,← sub_mul,← Complex.ofReal_mul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,phase_re]

lemma series_sq (m : ℕ) (q x : ℝ) :
    ‖series m q x‖ ^ 2 = ∑ i ∈ range m, ∑ j ∈ range m,
      q^i * q^j * Real.cos (((i:ℝ)-j)*x) := by
  rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
    series,map_sum,sum_mul_sum]
  simp only [Complex.re_sum,pair_re]

/-- For `m*x ≤ π`, each pair contributes a nonincreasing cosine. -/
lemma short {m : ℕ} {q y v : ℝ} (hq : 0 < q) (hy : 0 < y) (hl : y ≤ v)
    (hp : m*v ≤ Real.pi) : ‖series m q v‖ ≤ ‖series m q y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [series_sq,series_sq]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have hi' : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
  have hj' : (j:ℝ) < m := by exact_mod_cast mem_range.mp hj
  have hd : |(i:ℝ)-j| ≤ m := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  have hv := hy.trans_le hl
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.cos_abs,← Real.cos_abs (((i:ℝ)-j)*y),abs_mul,abs_mul,
    abs_of_pos hy,abs_of_pos hv]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    ((mul_le_mul_of_nonneg_right hd hv.le).trans hp)
    (mul_le_mul_of_nonneg_left hl (abs_nonneg _))

lemma denominator_sq {q : ℝ} (hq : 0 < q) (x : ℝ) :
    ‖step q x - 1‖^2 = q^2 + 1 - 2*(q*Real.cos x) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,map_one,mul_one,step,
    Complex.normSq_eq_norm_sq,norm_mul,phase_norm,Complex.norm_of_nonneg hq.le]
  simp only [mul_one,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,phase_re]

lemma numerator_max {m : ℕ} {q t : ℝ} (hq : 0 < q) (ht : m*t = Real.pi) (v : ℝ) :
    ‖step q v ^ m - 1‖ ≤ ‖step q t ^ m - 1‖ := by
  have hπ : phase Real.pi = -1 := by
    rw [phase,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  have he : step q t ^ m - 1 = -((q^m+1:ℝ):ℂ) := by
    rw [step_pow,ht,hπ]
    push_cast
    ring
  rw [he,norm_neg,Complex.norm_of_nonneg (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [step_pow,norm_mul,phase_norm,mul_one,Complex.norm_of_nonneg (by positivity),norm_one]

/-- At the half turn the numerator attains its maximum. The denominator
increases for the remainder of the frequency interval. -/
lemma long {m : ℕ} {q t v : ℝ} (hq : 0 < q) (ht : 0 < t)
    (he : m*t = Real.pi) (hl : t ≤ v) (hu : v ≤ Real.pi) :
    ‖series m q v‖ ≤ ‖series m q t‖ := by
  have hd : ‖step q t - 1‖ ≤ ‖step q v - 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [denominator_sq hq,denominator_sq hq]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi ht.le hu hl)
        hq.le) zero_le_two) _
  have hp : 0 < ‖step q v - 1‖ := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hu (ht.trans_le hl)
    rw [Real.cos_zero] at hc
    have hs := denominator_sq hq v
    nlinarith [mul_pos hq (sub_pos.mpr hc),sq_nonneg (q-1),norm_nonneg (step q v - 1)]
  have hprod (x : ℝ) : ‖series m q x‖ * ‖step q x - 1‖ = ‖step q x ^ m - 1‖ := by
    rw [← norm_mul,series,geom_sum_mul]
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [hprod]
  exact (numerator_max hq he v).trans ((hprod t).symm.le.trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))

/-- Translation of a geometric block contributes only a phase factor. -/
lemma block {n l m : ℕ} {w : ℕ → ℝ} {c q : ℝ} (hl : l+m ≤ n)
    (hw : ∀ i, w i = if l ≤ i ∧ i < l + m then c * q^(i-l) else 0) (x : ℝ) :
    wave n w x = (c:ℂ) * phase (l*x) * series m q x := by
  let f := fun i : ℕ => (w i:ℂ) * phase (i*x)
  have he : wave n w x = ∑ i ∈ range n, f i := by
    simp only [wave,f,phase,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hs : Ico l (l+m) ⊆ range n := by
    intro i hi
    exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le hl)
  have hz : ∀ i ∈ range n, i ∉ Ico l (l+m) → f i = 0 := by
    intro i _ hi
    simp only [mem_Ico] at hi
    simp [f,hw,hi]
  rw [he,← sum_subset hs hz,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,series,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have he' : w (l+i) = c*q^i := by
    rw [hw,ite_eq_left ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi' _⟩,Nat.add_sub_cancel_left]
  simp only [f,he',Complex.ofReal_mul,Nat.cast_add,add_mul,phase_add,step_pow]
  ring

end Geometric

/-- The Fourier comparison for an interval of geometric weights. -/
theorem blockWave {n : ℕ} {w : ℕ → ℝ} (hw : Block n w) {y v : ℝ}
    (hy : 0 < y) (hp : n*y ≤ Real.pi) (hl : y ≤ v) (hu : v ≤ Real.pi) :
    ‖wave n w v‖ ≤ ‖wave n w y‖ := by
  obtain ⟨l,m,hm,c,q,hc,hq,hw⟩ := hw
  rw [Geometric.block hm hw,Geometric.block hm hw,norm_mul,norm_mul,
    Geometric.phase_norm,mul_one,norm_mul,norm_mul,Geometric.phase_norm,mul_one,
    Complex.norm_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  rcases le_or_gt (m*v) Real.pi with hv | hv
  · exact Geometric.short hq hy hl hv
  have hm' : (0:ℝ) < m := pos_of_mul_pos_left (Real.pi_pos.trans hv) (hy.trans_le hl).le
  let t := Real.pi / m
  have hyt : y ≤ t := by
    rw [le_div_iff₀ hm',mul_comm]
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left m l).trans hm
    exact (mul_le_mul_of_nonneg_right hmn hy.le).trans hp
  have htv : t ≤ v := (div_le_iff₀ hm').mpr (by rw [mul_comm]; exact hv.le)
  have he : m*t = Real.pi := mul_div_cancel₀ _ hm'.ne'
  exact (Geometric.long hq (hy.trans_le hyt) he htv hu).trans
    (Geometric.short hq hy hyt he.le)

end
end MayerRatios.Concave
