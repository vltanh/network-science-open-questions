module

public import RankTilt.TwoExchanges

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

theorem abs_decompose (x y : ℝ) : |x| ≤ |x - y| + |y| := by
  simpa using (abs_add_le (x-y) y)

variable {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
variable {H : V → Finset V} {a b : ℝ} {U : Finset V} {e i f j : V}

theorem exterior_cost_first (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 10)
    {g : (Fin m ≃ V) → ℝ} (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π) (hi : i ∉ U) :
    let F := pairExponent m H a
    mean F b (fun π => g π * rankCost π i) ≤ 6 * mean F b g := by
  have hl := exteriorCost h hr hb U hu g hg hp i hi
    (fun r => harmonicTail m r.val) (fun _ => harmonic_nonneg _ _)
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (by have := hr.1; omega)
  rw [Fin.sum_univ_eq_sum_range,(cost_moments m).1,div_self hm.ne',mul_one] at hl
  exact hl

theorem exterior_cost_second (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 10)
    {g : (Fin m ≃ V) → ℝ} (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π) (hi : i ∉ U) :
    let F := pairExponent m H a
    mean F b (fun π => g π * rankCost π i ^ 2) ≤ 12 * mean F b g := by
  have hl := exteriorCost h hr hb U hu g hg hp i hi
    (fun r => harmonicTail m r.val ^ 2) (fun _ => sq_nonneg _)
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (by have := hr.1; omega)
  rw [Fin.sum_univ_eq_sum_range (fun r => harmonicTail m r ^ 2)] at hl
  apply hl.trans
  apply mul_le_mul_of_nonneg_right _ (mean_nonneg hp)
  linarith [(div_le_iff₀ hm).mpr (cost_moments m).2]

private theorem exterior_price (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 10)
    {g : (Fin m ≃ V) → ℝ} (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    (S : Finset V) (hn : ∀ v ∈ S, v ∉ U) (hc : S.card ≤ 4) :
    let F := pairExponent m H a
    mean F b (fun π => g π * ∑ v ∈ S, rankCost π v) ≤ 24 * mean F b g ∧
    mean F b (fun π => g π * (∑ v ∈ S, rankCost π v)^2) ≤ 192 * mean F b g := by
  let F := pairExponent m H a
  have hc' : (S.card:ℝ) ≤ 4 := by exact_mod_cast hc
  have hpos : 0 ≤ mean F b g := mean_nonneg hp
  constructor
  · simp only [mul_sum]
    rw [mean_sum]
    apply (sum_le_card_nsmul S _ (6 * mean F b g)
      (fun i hi => exterior_cost_first h hr hb hu hg hp (hn i hi))).trans
    rw [nsmul_eq_mul]
    nlinarith
  · apply le_trans (b:=mean F b (fun π => 4 * ∑ v ∈ S, g π * rankCost π v ^ 2))
    · refine mean_mono F b (fun π => ?_)
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((sum_square_card S (rankCost π)).trans
        (mul_le_mul_of_nonneg_right hc' (by positivity))) (hp π)
    · rw [mean_scale,mean_sum,show (192:ℝ) = 4*48 by norm_num, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (sum_le_card_nsmul S _ (12 * mean F b g)
        (fun i hi => exterior_cost_second h hr hb hu hg hp (hn i hi))).trans
      rw [nsmul_eq_mul]
      nlinarith

private theorem coarse_signed (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 10)
    {g : (Fin m ≃ V) → ℝ} (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    (hs : FreeSwaps U e i f j) (t : ℕ) :
    let F := pairExponent m H a
    |mean F b (fun π => g π * signedTest e i f j t π)| ≤
      (12*a + 1152*a^2*(D:ℝ)^2) * mean F b g := by
  let S := moving e i f j
  let F := pairExponent m H a
  let B := fun π => g π * signedTest e i f j t π
  let L := fun π : Fin m ≃ V => ∑ v ∈ S, rankCost π v
  let R := fun π => 2*a*D * L π
  have ha := hr.2.2.1
  have hr' (σ : Equiv.Perm V) (hσ : ∀ v, v ∉ S → σ v = v) (π : Fin m ≃ V) :
      R (relabel m σ π) = R π ∧ |F (relabel m σ π) - F π| ≤ R π := by
    refine ⟨?_,pairOscillation h ha S σ hσ π⟩
    exact congrArg (fun z => 2*a*D*z) (sum_equiv σ (permute_inside hσ) (fun _ _ => rfl))
  have hh := signed_exchange (a:=a) h hb hs g R hg hr' t
  have he := exterior_price h hr hb hu hg hp S (moving_disjoint hs) (moving_size _ _ _ _)
  have hB (π) : |B π| ≤ g π := by
    unfold B
    rw [abs_mul,abs_of_nonneg (hp π)]
    exact mul_le_of_le_one_right (hp π) (signed_le _ _ _ _ _ _)
  have hK (π : Fin m ≃ V) : |rankKernel e i f j π| ≤ L π :=
    kernel_rank_bound hs (by simp [S,moving]) (by simp [S,moving]) π
  have hm : |mean F b (fun π => B π * rankKernel e i f j π)| ≤ 24 * mean F b g := by
    apply (mean_abs _ _ _).trans
    apply le_trans _ he.1
    refine mean_mono F b (fun π => ?_)
    rw [abs_mul]
    exact mul_le_mul (hB π) (hK π) (abs_nonneg _) (hp π)
  have hR : mean F b (fun π => |B π| * R π ^ 2) ≤
      (2*a*D)^2 * (192 * mean F b g) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he.2 (sq_nonneg _))
    rw [← mean_scale]
    refine mean_mono F b (fun π => ?_)
    unfold R L
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB π) (sq_nonneg _)) (sq_nonneg _)
  have hpos : 0 ≤ mean F b g := mean_nonneg hp
  have hM : |b*a*crossSign H e i f j * mean F b (fun π => B π * rankKernel e i f j π)| ≤
      a*2*(24 * mean F b g) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb.1]
    gcongr
    · exact mul_le_of_le_one_left ha hb.2
    · exact cross_bound _ _ _ _ _
  let k := b*a*crossSign H e i f j * mean F b (fun π => B π * rankKernel e i f j π)
  have hmain : |4 * mean F b B| ≤
      6 * ((2*a*D)^2 * (192 * mean F b g)) + a*2*(24 * mean F b g) := by
    nth_rw 1 [show 4 * mean F b B = 4 * mean F b B + k - k by ring]
    exact (abs_sub _ _).trans
      (add_le_add (hh.trans (mul_le_mul_of_nonneg_left hR (by norm_num))) hM)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)] at hmain
  change |mean F b B| ≤ _
  linarith


/-- Control two exterior centred indicators against any nonnegative local rank test. -/
theorem pairCorrelation {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 5)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    (t : ℕ) (ht : t ≤ m) (e f : V) (he : e ∉ U) (hf : f ∉ U) (hne : e ≠ f) :
    let F := pairExponent m H a
    |mean F b (fun π => g π * (centredSite π t e * centredSite π t f))| ≤
      2000 * pairNoise m D a * mean F b g := by
  let F := pairExponent m H a
  let S := insert e (insert f U)
  have hm : 0 < m := by have := hr.1; omega
  have ha := hr.2.2.1
  have hg' : 0 ≤ mean F b g := mean_nonneg hp
  have hh (i) : mean F b (fun π => |g π| * (present π t i + (t:ℝ)/m)) ≤
      2 * mean F b g := by
    rw [← mean_scale]
    refine mean_mono F b (fun π => ?_)
    rw [abs_of_nonneg (hp π),mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [present_le π t i,probability_le ht hm]) (hp π)
  have hc : (S.card:ℝ) ≤ 7 := by
    exact_mod_cast (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ hu)))
  have hbad := average_collision F g b hm ht e f S _ (hh e) (hh f)
  have hgood := auxiliaries_bound (m:=m) regime_card hm S
    (fun i j => mean F b (fun π => g π * signedTest e i f j t π))
    ((12*a + 1152*a^2*(D:ℝ)^2) * mean F b g) (by positivity)
    (fun _ hi _ hj => coarse_signed h hr hb (by omega) hg hp (free_of_aux he hf hne hi hj) t)
  refine (abs_decompose _ _).trans ((add_le_add hbad hgood).trans ?_)
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  change _ ≤ 2000 * pairNoise m D a * mean F b g
  apply le_trans (b:=(30*(mean F b g)/(m:ℝ) +
    (12*a + 1152*a^2*(D:ℝ)^2) * mean F b g))
  · apply add_le_add _ le_rfl
    apply div_le_div_of_nonneg_right _ hm'.le
    nlinarith
  · unfold pairNoise
    calc
      _ = (30/(m:ℝ) + 12*a + 1152*a^2*(D:ℝ)^2) * mean F b g := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hg'
        field_simp
        nlinarith [mul_nonneg hm'.le ha,mul_nonneg hm'.le
          (mul_nonneg (sq_nonneg a) (sq_nonneg (D:ℝ)))]


end RankTilt
