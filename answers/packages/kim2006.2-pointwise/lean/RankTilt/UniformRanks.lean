module

public import RankTilt.Sensitivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} {m s t : ℕ} {S U : Finset V} {e i f j : V}
variable {F g h : (Fin m ≃ V) → ℝ}

theorem rankSupport.mono (hg : rankSupport S g) (hu : S ⊆ U) : rankSupport U g :=
  fun π ρ h => hg π ρ (fun i hi => h i (hu hi))

theorem rankSupport.mul (hg : rankSupport U g) (hh : rankSupport U h) :
    rankSupport U (fun π => g π*h π) :=
  fun π ρ hl => congrArg₂ (· * ·) (hg π ρ hl) (hh π ρ hl)

theorem rankSupport.abs (hg : rankSupport U g) : rankSupport U (fun π => |g π|) :=
  fun π ρ hl => congrArg (fun x : ℝ => |x|) (hg π ρ hl)

theorem support_present (t : ℕ) (hi : i ∈ U) :
    rankSupport U (fun π : Fin m ≃ V => present π t i) := by
  intro π ρ h
  simp only [present,h i hi]

theorem support_cost (hi : i ∈ U) :
    rankSupport U (fun π : Fin m ≃ V => rankCost π i ^ 2) := by
  intro π ρ h
  simp only [rankCost,h i hi]

theorem support_test (t : ℕ) (he : e ∈ U) (hi : i ∈ U) (hf : f ∈ U) (hj : j ∈ U) :
    rankSupport U (signedTest (m:=m) e i f j t) := by
  intro π ρ h
  simp only [signedTest,present,h e he,h i hi,h f hf,h j hj]

theorem support_kernel (he : e ∈ U) (hi : i ∈ U) (hf : f ∈ U) (hj : j ∈ U) :
    rankSupport U (rankKernel (m:=m) e i f j) := by
  intro π ρ h
  exact sum_congr rfl (fun t _ => by rw [support_test t he hi hf hj π ρ h])

variable [Fintype V] [Nonempty (Fin m ≃ V)]

theorem uniform_exterior (F : (Fin m ≃ V) → ℝ) (hm : 0 < m) (ht : t ≤ m)
    (hg : rankSupport U g) (hi : i ∉ U) :
    |mean F 0 (fun π => g π * present π t i) - mean F 0 g * ((t:ℝ)/m)| ≤
      U.card * mean F 0 (fun π => |g π|) / m := by
  let T := fun j (π : Fin m ≃ V) => g π * (present π t i - present π t j)
  have h₁ (j) (hj : j ∉ U) : mean F 0 (T j) = 0 := by
    let σ := relabel m (Equiv.swap i j)
    have hσ (π) : T j (σ π) = -T j π := by
      have he : g (σ π) = g π := by
        refine hg _ _ (fun v hv => ?_)
        unfold σ
        rw [rank_relabel,Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)]
      unfold T
      rw [he]
      simp only [σ,present_relabel,Equiv.swap_apply_left,Equiv.swap_apply_right]
      ring
    have hh := mean_zero_reindex F (T j) σ
    have hx (π) : T j (σ π) = -1 * T j π := by rw [hσ,neg_one_mul]
    simp only [hx,mean_scale] at hh
    linarith
  have h₂ (j) : |mean F 0 (T j)| ≤ mean F 0 (fun π => |g π|) := by
    apply (mean_abs _ _ _).trans
    refine mean_mono F 0 (fun π => ?_)
    rw [show T j π = g π * _ from rfl,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (present_diff_le _ _ _ _)
  have hsum : |∑ j, mean F 0 (T j)| ≤ U.card * mean F 0 (fun π => |g π|) := by
    rw [← sum_add_sum_compl U, sum_eq_zero (s:=Uᶜ) (fun j hj => h₁ j (mem_compl.mp hj)),add_zero]
    exact sum_abs_bound _ (fun j _ => h₂ j)
  have hcard : Fintype.card V = m := regime_card
  have h₃ : ∑ j, mean F 0 (T j) =
      mean F 0 (fun π => g π * present π t i) * m - mean F 0 g * t := by
    rw [← mean_sum]
    have he (π : Fin m ≃ V) : (∑ j, T j π) =
        (g π * present π t i) * m - g π * t := by
      unfold T
      rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hcard,present_total π ht]
      ring
    simp only [he,mean_sub,mean_mul]
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [h₃] at hsum
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,
    mul_assoc,div_mul_cancel₀ _ hp.ne']
  exact hsum

theorem uniform_one (F : (Fin m ≃ V) → ℝ) (hm : 0 < m) (ht : t ≤ m) (i : V) :
    mean F 0 (fun π => present π t i) = (t:ℝ)/m := by
  have h := uniform_exterior F hm ht (U:=∅) (g:=fun _ => 1) (fun _ _ _ => rfl)
    (show i ∉ (∅ : Finset V) by simp)
  simpa [mean_const,sub_eq_zero] using h

private theorem uniform_two (F : (Fin m ≃ V) → ℝ) (hm : 0 < m)
    (hs : s ≤ m) (ht : t ≤ m) (hg : rankSupport U g)
    (he : e ∉ U) (hi : i ∉ U) (hne : e ≠ i) :
    |mean F 0 (fun π => g π * (present π s e * present π t i)) -
      mean F 0 g * ((s:ℝ)/m) * ((t:ℝ)/m)| ≤
      (2*U.card+1) * mean F 0 (fun π => |g π|) / m := by
  let G := fun π => g π * present π s e
  have hh : rankSupport (insert e U) G :=
    (hg.mono (subset_insert _ _)).mul (support_present _ (mem_insert_self _ _))
  have h₁ := uniform_exterior F hm ht hh (show i ∉ insert e U by simp [hi,hne.symm])
  have h₂ := uniform_exterior F hm hs hg he
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h₃ : mean F 0 (fun π => |G π|) ≤ mean F 0 (fun π => |g π|) := by
    refine mean_mono _ _ (fun π => ?_)
    unfold G
    rw [abs_mul,abs_of_nonneg (present_nonneg _ _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (present_le _ _ _)
  simp only [G,mul_assoc,card_insert_of_notMem he,Nat.cast_succ] at h₁
  let d := mean F 0 (fun π => g π * present π s e) - mean F 0 g * ((s:ℝ)/m)
  have h₄ : |d*((t:ℝ)/m)| ≤ U.card * mean F 0 (fun π => |g π|) / m := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (t:ℝ)/m by positivity)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (probability_le ht hm)).trans h₂
  have h₅ := h₁.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (by positivity)) hm'.le)
  rw [abs_le] at h₅ h₄ ⊢
  unfold d at h₄
  constructor
  · linear_combination h₄.1 + h₅.1
  · linear_combination h₄.2 + h₅.2

def sync (e i : V) (s t : ℕ) (π : Fin m ≃ V) : ℝ :=
  (present π s e - present π s i) * (present π t e - present π t i)

omit [Fintype V] [Nonempty (Fin m ≃ V)] in
theorem sync_le (e i : V) (s t : ℕ) (π : Fin m ≃ V) :
    |sync e i s t π| ≤ present π t e + present π t i := by
  rw [sync,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (present_diff_le _ _ _ _)).trans
    (present_diff_add _ _ _ _)

omit [Fintype V] [Nonempty (Fin m ≃ V)] in
theorem sync_support (s t : ℕ) (he : e ∈ U) (hi : i ∈ U) :
    rankSupport U (sync (m:=m) e i s t) := by
  intro π ρ h
  simp only [sync,present,h _ he,h _ hi]


theorem covariance_bounds {m s t : ℕ} (hm : 0 < m) (hs : s ≤ m) (ht : t ≤ m) :
    0 ≤ covariance m s t ∧ covariance m s t ≤ (t:ℝ)/m := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  unfold covariance
  constructor
  · rw [sub_nonneg]
    field_simp
    rcases le_total s t with h|h
    · rw [min_eq_left h,mul_comm]
      gcongr
    · rw [min_eq_right h]
      gcongr
  · exact (sub_le_self _ (by positivity)).trans (by gcongr; exact min_le_right _ _)

private theorem sync_mean (F : (Fin m ≃ V) → ℝ) (hm : 0 < m)
    (hs : s ≤ m) (ht : t ≤ m) (hg : rankSupport U g)
    (he : e ∉ U) (hi : i ∉ U) (hne : e ≠ i) :
    |mean F 0 (fun π => g π * sync e i s t π) - 2 * covariance m s t * mean F 0 g| ≤
      (6*U.card+2) * mean F 0 (fun π => |g π|) / m := by
  have hd (π : Fin m ≃ V) (v : V) : present π s v * present π t v =
      present π (min s t) v := by
    simp only [present,alive,lt_min_iff]
    split_ifs <;> simp_all
  have hfun (π) : g π * sync e i s t π =
      g π * present π (min s t) e + g π * present π (min s t) i -
      g π * (present π s e * present π t i) - g π * (present π s i * present π t e) := by
    rw [← hd,← hd,sync]
    ring
  simp only [hfun,mean_sub,mean_add]
  have hn := (min_le_left s t).trans hs
  have h₁ := uniform_exterior F hm hn hg he
  have h₂ := uniform_exterior F hm hn hg hi
  have h₃ := uniform_two F hm hs ht hg he hi hne
  have h₄ := uniform_two F hm hs ht hg hi he hne.symm
  unfold covariance
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor
  · linear_combination h₁.1 + h₂.1 + h₃.2 + h₄.2
  · linear_combination h₁.2 + h₂.2 + h₃.1 + h₄.1


/-- The mixed rank test under a uniform order agrees with the independent kernel up to a collision error. -/
theorem uniformKernel {V : Type} [Fintype V] {m : ℕ} [Nonempty (Fin m ≃ V)]
    (F : (Fin m ≃ V) → ℝ) (hm : 0 < m) (s t : ℕ) (hs : s ≤ m) (ht : t ≤ m)
    (e i f j : V) (h₁ : e ≠ i) (h₂ : f ≠ j) (h₃ : e ≠ f)
    (h₄ : e ≠ j) (h₅ : i ≠ f) (h₆ : i ≠ j) :
    |mean F 0 (fun π => signedTest e i f j t π * signedTest e i f j s π) -
      4 * covariance m s t ^ 2| ≤ 100 * ((t:ℝ)/m) / m := by
  let G := sync (m:=m) f j s t
  let U := ({f,j} : Finset V)
  let p := (t:ℝ)/m
  let K := covariance m s t
  have he : rankSupport U G := sync_support s t (by simp [U]) (by simp [U])
  have hc : U.card = 2 := by simp [U,h₂]
  have hv := sync_mean F hm hs ht he (show e ∉ U by simp [U,h₃,h₄])
    (show i ∉ U by simp [U,h₅,h₆]) h₁
  rw [hc] at hv
  have hE : mean F 0 (fun π => |G π|) ≤ 2 * p := by
    apply (mean_mono F 0 (fun π => sync_le f j s t π)).trans_eq
    rw [mean_add,uniform_one F hm ht,uniform_one F hm ht,two_mul]
  have h₇ := sync_mean F hm hs ht (U:=∅) (g:=fun _ => 1) (fun _ _ _ => rfl)
    (by simp) (by simp) h₂
  simp only [one_mul,mean_const,mul_one,abs_one,card_empty,Nat.cast_zero,mul_zero,zero_add] at h₇
  obtain ⟨hk,hk'⟩ := covariance_bounds hm hs ht
  have hP : 0 ≤ p := by unfold p; positivity
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have ha : |2*K * (mean F 0 G-2*K)| ≤ 2*p*(2/(m:ℝ)) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2 * K by unfold K; positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk' (by norm_num)) h₇ (abs_nonneg _) (by positivity)
  have heq (π) : signedTest e i f j t π * signedTest e i f j s π = G π * sync e i s t π := by
    unfold G sync signedTest
    ring
  simp only [heq]
  have hb := hv.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (by positivity)) hm'.le)
  norm_num at hb
  change |mean F 0 (fun π => G π * sync e i s t π) - 4 * K^2| ≤ 100 * p / m
  rw [abs_le] at ha hb ⊢
  unfold K at *
  have hz : 0 ≤ p/m := by positivity
  constructor
  · linear_combination hb.1 + ha.1 + 68*hz
  · linear_combination hb.2 + ha.2 + 68*hz


end RankTilt
