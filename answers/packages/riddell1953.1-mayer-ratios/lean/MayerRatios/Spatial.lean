module

public import MayerRatios.SpatialTail

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset
open scoped Classical
noncomputable section

/-- A radial bound controls every interval through the renewal comparison. -/
private lemma interval {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {B : ℝ} (hB : 0 < B)
    (edge : ∀ x, 0 ≤ x → x < (growth f)⁻¹ →
      ((growth f)⁻¹-x) * (stepSeries (rooted f) x)^(d+1) ≤ B)
    (k m : ℕ) (hm : 0 < m) :
    (∑ j ∈ range m, rooted f (k+j) / growth f ^ (k+j))^(d+1) ≤
      (Real.exp 1 ^ (d+1) * (2 * growth f * B)) * m := by
  let r := (growth f)⁻¹
  have hg : 0 < growth f := Real.exp_pos _
  have hr : 0 < r := inv_pos.mpr hg
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  let q := (m:ℝ)⁻¹ + 1
  have hq : 1 < q := lt_add_of_pos_left _ (inv_pos.mpr hp)
  have hq₀ := zero_lt_one.trans hq
  let x := r/q
  have hx : 0 < x := div_pos hr hq₀
  have hx' : x < r := div_lt_self hr hq
  have hu := (growthBounds hd hf).2.2.1
  have hv (n : ℕ) := zero_le_one.trans (hu n).1
  have hs := (uniformEdge hd hf x hx.le hx').1
  have horigin : (∑ j ∈ range m, rooted f j / growth f ^ j) ≤
      Real.exp 1 * stepSeries (rooted f) x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range m)
      fun n _ => mul_nonneg (hv n) (pow_nonneg hx.le _)) (Real.exp_pos _).le)
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
    have hqj : q^j ≤ Real.exp 1 := by
      refine (pow_le_pow_left₀ hq₀.le (Real.add_one_le_exp _) j).trans ?_
      rw [← Real.exp_natCast_mul,Real.exp_le_exp,← div_eq_mul_inv]
      exact (div_le_one hp).mpr hj'
    rw [div_eq_mul_inv,← inv_pow]
    change rooted f j * r^j ≤ _
    have he : x*q = r := div_mul_cancel₀ _ hq₀.ne'
    rw [← he,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hqj (mul_nonneg (hv j) (pow_pos hx j).le)]
  have hinter := (renewalIntervals hd hf k m).trans horigin
  have hnonneg : 0 ≤ ∑ j ∈ range m, rooted f (k+j) / growth f ^ (k+j) :=
    sum_nonneg fun _ _ => div_nonneg (hv _) (pow_pos hg _).le
  refine (pow_le_pow_left₀ hnonneg hinter (d+1)).trans ?_
  rw [mul_pow,mul_assoc (Real.exp 1 ^ (d+1))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : growth f * ((m:ℝ)+1) * (r-x) = 1 := by
    unfold x q r
    field_simp
    ring
  calc
    _ = growth f * ((m:ℝ)+1) * ((r-x) * (stepSeries (rooted f) x)^(d+1)) := by
      rw [← mul_assoc,he,one_mul]
    _ ≤ growth f * ((m:ℝ)+1) * B :=
      mul_le_mul_of_nonneg_left (edge x hx.le hx') (by positivity)
    _ ≤ _ := by
      have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
      linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hg hB).le]

/-- A one-sided window from the curvature estimate bounds a coefficient by a local average. -/
private lemma window {u : ℕ → ℝ} {g A : ℝ} {N n : ℕ} (hg : 0 < g) (hA : 0 < A)
    (hu : ∀ j, 0 < u j) (hn : 2*N+5 ≤ n)
    (hc : ∀ j, N ≤ j → u (j+1)^2 ≤ Real.exp (A / (j+1:ℝ)) * u j * u (j+2)) :
    let v := fun i => u i / g^i
    let m := ⌊Real.sqrt (n+1:ℝ)⌋₊
    ∃ k : ℕ, (m:ℝ) * v n ≤ Real.exp (2*A) * ∑ j ∈ range m, v (k+j) := by
  intro v m
  obtain ⟨_,h₂,h₃,_⟩ := Decay.width (n := n) (by omega)
  let D := 2*A / (n+1:ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  let w := fun i => -Real.log (v i)
  have hb : ∀ j, n-m ≤ j → w (j+2) - w (j+1) ≤ w (j+1) - w j + D := by
    intro j hj
    have hd : A / (j+1:ℝ) ≤ D := by
      unfold D
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
      linarith only [mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1 ≤ 2*(j+1)) hA.le]
    have hl := Real.log_le_log (pow_pos (hu (j+1)) 2) (hc j (by omega))
    rw [Real.log_pow,Real.log_mul (mul_pos (Real.exp_pos _) (hu j)).ne' (hu _).ne',
      Real.log_mul (Real.exp_pos _).ne' (hu j).ne',Real.log_exp] at hl
    simp only [w,v,Real.log_div (hu _).ne' (pow_pos hg _).ne',Real.log_pow]
    push_cast at hl ⊢
    linarith only [hl,hd]
  obtain ⟨k,hk⟩ := Decay.nearby (show m ≤ n by omega) hD hb
  have ht : (m:ℝ)^2 * D ≤ 2*A := by
    refine (mul_le_mul_of_nonneg_right h₃ hD).trans ?_
    unfold D
    rw [mul_div_cancel₀ _ (by positivity)]
  have hv (j : ℕ) : 0 < v j := div_pos (hu j) (pow_pos hg j)
  refine ⟨k,?_⟩
  have hconst : (m:ℝ) * v n = ∑ _j ∈ range m, v n := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [mul_sum,hconst]
  refine sum_le_sum fun j hj => ?_
  rw [← Real.log_le_log_iff (hv _) (mul_pos (Real.exp_pos _) (hv _)),
    Real.log_mul (Real.exp_pos _).ne' (hv _).ne',Real.log_exp]
  have hl := hk j (mem_range.mp hj)
  unfold w at hl
  linarith only [hl,ht]

private lemma local_bound {n d : ℕ} {v S E L : ℝ} (hv : 0 ≤ v) (hE : 0 ≤ E) :
    let m := ⌊Real.sqrt (n+1:ℝ)⌋₊
    0 < m → (m:ℝ) * v ≤ E * S → S^(d+1) ≤ L * m →
      v^(2*(d+1)) * (n+1:ℝ)^d ≤ (E^(d+1)*L)^2 * 4^d := by
  intro m hm hw hs
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : v^(d+1) * (m:ℝ)^d ≤ E^(d+1) * L := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = ((m:ℝ) * v)^(d+1) := by rw [mul_pow,pow_succ (m:ℝ) d]; ring
      _ ≤ (E * S)^(d+1) := pow_le_pow_left₀ (mul_nonneg hp.le hv) hw _
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (pow_nonneg hE _)
  have h₂ : (n+1:ℝ) ≤ (m:ℝ)^2*4 := by
    have h : Real.sqrt (n+1:ℝ) < (m:ℝ)+1 := Nat.lt_floor_add_one _
    have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hh : Real.sqrt (n+1:ℝ) ≤ 2*m := by linarith
    have hh' := (Real.sqrt_le_left (by positivity)).mp hh
    nlinarith
  calc
    _ ≤ v^(2*(d+1)) * ((m:ℝ)^2*4)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ d) (pow_nonneg hv _)
    _ = (v^(d+1)*(m:ℝ)^d)^2 * 4^d := by
      rw [mul_pow,← mul_assoc, mul_pow,Nat.mul_comm 2 (d+1),pow_mul,
        ← pow_mul (m:ℝ),Nat.mul_comm 2 d,pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h₁ 2) (by positivity)

lemma dimension_decay {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (edge : ∃ B : ℝ, 0 < B ∧
      ∀ x : ℝ, 0 ≤ x → x < (growth f)⁻¹ →
        ((growth f)⁻¹-x) * (stepSeries (rooted f) x)^(d+1) ≤ B) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      (rooted f n / growth f ^ n)^(2*(d+1)) * (n+1:ℝ)^d ≤ B := by
  obtain ⟨B,hB,h⟩ := edge
  obtain ⟨A,hA,N,hc⟩ := curvature
  have hg : 0 < growth f := Real.exp_pos _
  have hu := (growthBounds hd hf).2.2.1
  have hp (j : ℕ) := zero_lt_one.trans_le (hu j).1
  let L := Real.exp 1 ^ (d+1) * (2 * growth f * B)
  let D := (Real.exp (2*A) ^ (d+1) * L)^2 * 4^d
  refine ⟨max D ((2*N+5:ℝ)^d),by positivity,?_⟩
  intro n
  have hv := div_pos (hp n) (pow_pos hg n)
  by_cases hn : 2*N+5 ≤ n
  · obtain ⟨k,hw⟩ := window hg hA hp hn (hc d hd f hf)
    have hm := (Decay.width (n := n) (by omega)).1
    have hs := interval hd hf hB h k _ hm
    exact (local_bound (n := n) hv.le (Real.exp_pos _).le hm hw hs).trans (le_max_left _ _)
  · have hn' : (n+1:ℝ) ≤ 2*N+5 := by
      exact_mod_cast (show n+1 ≤ 2*N+5 by omega)
    have h₁ := (div_le_one (pow_pos hg n)).mpr (hu n).2
    refine le_trans ?_ (le_max_right _ _)
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hv.le h₁)).trans
      (pow_le_pow_left₀ (by positivity) hn' d)

end
end MayerRatios.Away
