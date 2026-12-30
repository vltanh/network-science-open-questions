module

public import MayerRatios.Connected
public import MayerRatios.Decay
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace MayerRatios.Jacobi

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Matrix

private def gram (u : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => u (i.val+j.val)

private lemma gram_form (u : ℕ → ℝ) (m : ℕ) (a : Fin m → ℝ) :
    star a ⬝ᵥ gram u m *ᵥ a = hankel u m a := by
  simp only [gram,Matrix.mulVec,dotProduct,Matrix.of_apply,star_trivial,hankel,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private def pad {m : ℕ} (a : Fin m → ℝ) (i : ℕ) : ℝ :=
  if h : i < m then a ⟨i,h⟩ else 0

private lemma sum_pad {m k : ℕ} (h : m ≤ k) (a : Fin m → ℝ) (g : ℕ → ℝ) :
    (∑ i : Fin k, pad a i.val * g i.val) = ∑ i : Fin m, a i * g i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => pad a i * g i)]
  have he : (∑ i ∈ range m, pad a i * g i) = ∑ i ∈ range k, pad a i * g i := by
    apply sum_subset (range_mono h)
    intro i _ hi
    simp [pad,mem_range.not.mp hi]
  rw [← he,← Fin.sum_univ_eq_sum_range (fun i => pad a i * g i)]
  simp [pad]

private lemma hankel_pad {m k : ℕ} (h : m ≤ k) (a : Fin m → ℝ) (u : ℕ → ℝ) :
    hankel u k (fun i => pad a i.val) = hankel u m a := by
  simp only [hankel,mul_assoc,← mul_sum]
  rw [sum_pad h a (fun i => ∑ j : Fin k, pad a j.val * u (i+j.val))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_pad h a (fun j => u (i.val+j))]

/-- A null vector for a Hankel form is orthogonal to every monomial. -/
private lemma orthogonal {u : ℕ → ℝ} (hs : ∀ k (c : Fin k → ℝ), 0 ≤ hankel u k c)
    {m : ℕ} {a : Fin m → ℝ} (ha : hankel u m a = 0) (n : ℕ) :
    ∑ i ∈ range m, pad a i * u (n+i) = 0 := by
  let k := m+n+1
  have hk : m ≤ k := by unfold k; omega
  have hp : (gram u k).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro i j
      simp [gram,Nat.add_comm]
    intro c
    rw [gram_form]
    exact hs _ _
  let c := fun i : Fin k => pad a i.val
  have he : gram u k *ᵥ c = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    rw [gram_form,hankel_pad hk a u,ha]
  have hm := congrFun he ⟨n,by unfold k; omega⟩
  change (∑ i : Fin k, u (n+i.val) * pad a i.val) = 0 at hm
  simp_rw [mul_comm (u _)] at hm
  rw [sum_pad hk a (fun i => u (n+i))] at hm
  rw [← Fin.sum_univ_eq_sum_range (fun i => pad a i * u (n+i))]
  simpa [pad] using hm

private lemma shifted_ratio {v : ℕ → ℝ} (hp : ∀ n, 0 < v n)
    (ht : Tendsto (fun n => v (n+1) / v n) atTop (𝓝 1)) (i : ℕ) :
    Tendsto (fun n => v (n+i) / v n) atTop (𝓝 1) := by
  induction i with
  | zero => simp [div_self (hp _).ne']
  | succ i ih =>
    have h := (ht.comp (tendsto_add_atTop_nat i)).mul ih
    rw [one_mul] at h
    refine h.congr fun n => ?_
    rw [Function.comp_apply,div_mul_div_cancel₀ (hp _).ne',Nat.add_assoc]

private lemma coefficient_sum {v : ℕ → ℝ} (hp : ∀ n, 0 < v n)
    (ht : Tendsto (fun n => v (n+1) / v n) atTop (𝓝 1))
    {m : ℕ} {a : ℕ → ℝ} (ha : ∀ n, ∑ i ∈ range m, a i * v (n+i) = 0) :
    ∑ i ∈ range m, a i = 0 := by
  have h : Tendsto (fun n => ∑ i ∈ range m, a i * (v (n+i) / v n)) atTop
      (𝓝 (∑ i ∈ range m, a i)) := by
    apply tendsto_finsetSum
    intro i _
    simpa using (shifted_ratio hp ht i).const_mul (a i)
  simp_rw [← mul_div_assoc,← sum_div,ha,zero_div] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private def partialSum (a : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range (i+1), a j

private lemma by_parts (a v : ℕ → ℝ) (n m : ℕ) :
    ∑ i ∈ range (m+1), a i * v (n+i) =
      partialSum a m * v (n+m) + (∑ i ∈ range m, partialSum a i * v (n+i)) -
        ∑ i ∈ range m, partialSum a i * v (n+1+i) := by
  induction m with
  | zero => simp [partialSum]
  | succ m ih =>
    have hp : partialSum a (m+1) = partialSum a m + a (m+1) := sum_range_succ _ _
    rw [sum_range_succ,ih,sum_range_succ (fun i => partialSum a i * v (n+i)),
      sum_range_succ (fun i => partialSum a i * v (n+1+i)),hp,
      show n+1+m = n+(m+1) by omega]
    ring

private lemma shift_null {v : ℕ → ℝ} (hz : Tendsto v atTop (𝓝 0))
    {m : ℕ} {a : ℕ → ℝ} (ha : ∀ n, ∑ i ∈ range (m+1), a i * v (n+i) = 0)
    (he : partialSum a m = 0) (n : ℕ) :
    ∑ i ∈ range m, partialSum a i * v (n+i) = 0 := by
  let w := fun k => ∑ i ∈ range m, partialSum a i * v (k+i)
  have hw (k : ℕ) : w (k+1) = w k := by
    have h := ha k
    rw [by_parts,he,zero_mul,zero_add] at h
    exact (sub_eq_zero.mp h).symm
  have hc (k : ℕ) : w k = w 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hw k).trans ih
  have ht : Tendsto w atTop (𝓝 0) := by
    have h := tendsto_finsetSum (range m)
      (fun i _ => (hz.comp (tendsto_add_atTop_nat i)).const_mul (partialSum a i))
    simpa [Function.comp_def,w] using h
  change w n = 0
  refine (hc n).trans ?_
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (hc k).symm) ht

/-- Decay and a unit ratio limit exclude nonzero constant-coefficient recurrences. -/
private lemma independent {v : ℕ → ℝ} (hp : ∀ n, 0 < v n)
    (ht : Tendsto (fun n => v (n+1) / v n) atTop (𝓝 1))
    (hz : Tendsto v atTop (𝓝 0)) (m : ℕ) (a : ℕ → ℝ)
    (ha : ∀ n, ∑ i ∈ range m, a i * v (n+i) = 0) : ∀ i < m, a i = 0 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have he : partialSum a m = 0 := coefficient_sum hp ht ha
    have hb := ih (partialSum a) (shift_null hz ha he)
    have hc (j : ℕ) (hj : j ≤ m) : partialSum a j = 0 := by
      rcases hj.eq_or_lt with rfl|h
      · exact he
      exact hb j h
    intro i hi
    cases i with
    | zero => simpa [partialSum] using hc 0 (Nat.zero_le _)
    | succ i =>
      have h : partialSum a i + a (i+1) = 0 := (sum_range_succ a (i+1)).symm.trans
        (hc (i+1) (by omega))
      rwa [hc i (by omega),zero_add] at h

lemma radius_moment {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    rooted f n / growth f^n = radius f^n * moment f n := by
  have h : moment f n = mass f^n * rooted f n := by
    rw [moment,graphMayer_eq_mayer hf,mayer,mul_assoc,mul_div_cancel₀ _ (by positivity),
      ← mul_assoc,← mul_pow,neg_mul_neg,one_mul]
  have hg : 0 < growth f := Real.exp_pos _
  have hm : 0 < mass f := hf.pos
  rw [h,radius,inv_pow,mul_pow]
  field_simp

lemma ratio {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let v := fun n => rooted f n / growth f^n
    Tendsto (fun n => v (n+1) / v n) atTop (𝓝 1) := by
  intro v
  obtain ⟨hr,ht,_⟩ := activityLaw hd hf
  have he : Tendsto (fun n : ℕ => 1 + 1/(n+1:ℝ)) atTop (𝓝 1) := by
    have hl : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa using hl.const_add 1
  have h := (ht.const_mul (-(radius f))).mul he
  rw [neg_mul_neg,mul_inv_cancel₀ hr.ne',one_mul] at h
  refine h.congr fun n => ?_
  have hm : 0 < mass f := hf.pos
  have hg : 0 < growth f := Real.exp_pos _
  have hu : 0 < rooted f n := zero_lt_one.trans_le ((growthBounds hd hf).2.2.1 n).1
  have hm' : (-mass f)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hm.ne')
  unfold v
  rw [radius,show n+2 = n+1+1 by rfl,mayer,mayer,pow_succ,pow_succ,Nat.cast_add_one]
  field_simp

private lemma vanishing {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    Tendsto (fun n => rooted f n / growth f^n) atTop (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := densityDecay
  have h : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n+1:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  refine squeeze_zero ?_ ?_ ((tendsto_const_nhds (x := K)).div_atTop h)
  · intro n
    have hu := zero_le_one.trans ((growthBounds hd hf).2.2.1 n).1
    have hg : 0 < growth f := Real.exp_pos _
    positivity
  intro n
  exact (le_div_iff₀ (by positivity)).mpr (hK d hd f hf n)

end
end MayerRatios.Jacobi

namespace MayerRatios

open Filter Topology Finset Jacobi

/-- A positive shifted Hankel functional from a repulsive gas is strictly positive on nonzero squares. -/
theorem strictShift {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (j : ℕ)
    (hs : ∀ k (c : Fin k → ℝ), 0 ≤ hankel (fun n => moment f (n+j)) k c)
    (m : ℕ) (a : Fin m → ℝ) (ha : a ≠ 0) :
    0 < hankel (fun n => moment f (n+j)) m a := by
  refine (hs m a).lt_of_ne ?_
  intro he
  let v := fun n => rooted f n / growth f^n
  have hp (n : ℕ) : 0 < v n := div_pos
    (zero_lt_one.trans_le ((growthBounds hd hf).2.2.1 n).1) (pow_pos (Real.exp_pos _) n)
  have hr := (activityLaw hd hf).1
  let c := fun i => pad a i / radius f^i
  have hc (n : ℕ) : ∑ i ∈ range m, c i * v (n+i+j) = 0 := by
    calc
      _ = radius f^(n+j) * ∑ i ∈ range m, pad a i * moment f (n+i+j) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold c v
        rw [radius_moment hf,show n+i+j = (n+j)+i by omega,pow_add _ (n+j)]
        field_simp
      _ = 0 := by rw [orthogonal hs he.symm n,mul_zero]
  have ht : Tendsto (fun n => v (n+1+j) / v (n+j)) atTop (𝓝 1) := by
    refine ((ratio hd hf).comp (tendsto_add_atTop_nat j)).congr fun n => ?_
    simp only [Function.comp_apply,show n+1+j = n+j+1 by omega,v]
  have hz := independent (v := fun n => v (n+j)) (fun n => hp _) ht
    ((vanishing hd hf).comp (tendsto_add_atTop_nat j)) m c hc
  apply ha
  funext i
  have h := hz i.val i.isLt
  simpa [c,pad,div_eq_zero_iff,pow_ne_zero _ hr.ne'] using h

/-- A positive Hankel functional from a repulsive gas is strictly positive on nonzero squares. -/
theorem strictHankel {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hs : ∀ k (c : Fin k → ℝ), 0 ≤ hankel (moment f) k c)
    (m : ℕ) (a : Fin m → ℝ) (ha : a ≠ 0) :
    0 < hankel (moment f) m a := by
  exact strictShift hd hf 0 hs m a ha

end MayerRatios
