module

public import RankTilt.UniformRanks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D t : ℕ} [Nonempty (Fin m ≃ V)]
variable {H : V → Finset V} {a b C : ℝ} {U : Finset V} {e i f j : V}
variable {F g g₁ g₂ : (Fin m ≃ V) → ℝ}

def costScale (m t : ℕ) : ℝ := 1 + harmonicTail m t ^ 2

theorem costScale_one (m t : ℕ) : 1 ≤ costScale m t :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem costScale_nonneg (m t : ℕ) : 0 ≤ costScale m t :=
  zero_le_one.trans (costScale_one _ _)

/-- Absolute expectation and every cost-weighted second moment needed for one test. -/
structure Envelope (F : (Fin m ≃ V) → ℝ) (b : ℝ) (t : ℕ) (C : ℝ)
    (g : (Fin m ≃ V) → ℝ) : Prop where
  first : mean F b (fun π => |g π|) ≤ C
  second (v : V) : mean F b (fun π => |g π| * rankCost π v ^ 2) ≤ 12 * C * costScale m t

theorem Envelope.nonneg (h : Envelope F b t C g) : 0 ≤ C :=
  (mean_nonneg (fun _ => abs_nonneg _)).trans h.first

omit [Nonempty (Fin m ≃ V)] in
theorem Envelope.mono {B : ℝ} (h : Envelope F b t C g) (hh : C ≤ B) :
    Envelope F b t B g :=
  ⟨h.first.trans hh,fun v => (h.second v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num)) (costScale_nonneg _ _))⟩

omit [Nonempty (Fin m ≃ V)] in
theorem Envelope.congr {g' : (Fin m ≃ V) → ℝ} (h : Envelope F b t C g)
    (he : ∀ π, g π = g' π) : Envelope F b t C g' := funext he ▸ h

theorem Envelope.sub (h₁ : Envelope F b t C g₁) (h₂ : Envelope F b t C g₂) :
    Envelope F b t (2*C) (fun π => g₁ π - g₂ π) := by
  constructor
  · apply (mean_mono _ _ (fun π => abs_sub (g₁ π) (g₂ π))).trans
    rw [mean_add,two_mul]
    exact add_le_add h₁.first h₂.first
  · intro v
    apply (mean_mono _ _ (fun π => mul_le_mul_of_nonneg_right
      (abs_sub (g₁ π) (g₂ π)) (sq_nonneg (rankCost π v)))).trans
    simp only [add_mul,mean_add]
    linarith [h₁.second v,h₂.second v]

theorem exterior_live (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 10) (ht : t ≤ m)
    (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π) (hi : i ∉ U) :
    let F := pairExponent m H a
    mean F b (fun π => g π * present π t i) ≤ 6 * ((t:ℝ)/m) * mean F b g := by
  have hl := exteriorCost h hr hb U hu g hg hp i hi
    (fun r => alive t r.val) (fun _ => by unfold alive; split <;> norm_num)
  rw [Fin.sum_univ_eq_sum_range,liveSum ht] at hl
  exact hl

theorem exterior_live_second (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 10) (ht : t ≤ m)
    (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π) (hi : i ∉ U) :
    let F := pairExponent m H a
    mean F b (fun π => g π * (present π t i * rankCost π i ^ 2)) ≤
      24 * ((t:ℝ)/m) * costScale m t * mean F b g := by
  have hl := exteriorCost h hr hb U hu g hg hp i hi
    (fun r => alive t r.val * harmonicTail m r.val ^ 2)
    (fun _ => mul_nonneg (by unfold alive; split <;> norm_num) (sq_nonneg _))
  rw [Fin.sum_univ_eq_sum_range (fun r => alive t r * harmonicTail m r ^ 2)] at hl
  apply hl.trans
  apply mul_le_mul_of_nonneg_right _ (mean_nonneg hp)
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (cost_partial ht)
    (Nat.cast_nonneg (α:=ℝ) m)) (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by unfold costScale; ring)

theorem Envelope.live (henv : Envelope (pairExponent m H a) b t C g)
    (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 9) (ht : t ≤ m)
    (hg : rankSupport U g) (hi : i ∉ U) :
    Envelope (pairExponent m H a) b t (6 * ((t:ℝ)/m) * C) (fun π => g π * present π t i) := by
  have hc := henv.nonneg
  have hs := costScale_nonneg m t
  have hu' : U.card ≤ 10 := by omega
  have hp (π) : 0 ≤ |g π| := abs_nonneg _
  have he (π) : |g π * present π t i| = |g π| * present π t i := by
    rw [abs_mul,abs_of_nonneg (present_nonneg _ _ _)]
  constructor
  · simp only [he]
    exact (exterior_live h hr hb hu' ht hg.abs hp hi).trans
      (mul_le_mul_of_nonneg_left henv.first (by positivity))
  · intro v
    simp only [he]
    by_cases hv : i = v
    · subst v
      simp only [mul_assoc]
      apply (exterior_live_second h hr hb hu' ht hg.abs hp hi).trans
      apply (mul_le_mul_of_nonneg_left henv.first (by positivity)).trans
      nlinarith [show 0 ≤ ((t:ℝ)/m) * C * costScale m t by positivity]
    let Z := fun π => |g π| * rankCost π v ^ 2
    have hn : rankSupport (insert v U) Z :=
      (hg.abs.mono (subset_insert _ _)).mul (support_cost (mem_insert_self _ _))
    have hz (π) : 0 ≤ Z π := by unfold Z; positivity
    have hu'' : (insert v U).card ≤ 10 := (card_insert_le _ _).trans (Nat.succ_le_succ hu)
    have hh := exterior_live h hr hb hu'' ht hn hz (show i ∉ insert v U by simp [hi,hv])
    simp only [Z] at hh
    simp only [mul_right_comm _ (present _ _ i) _]
    exact hh.trans ((mul_le_mul_of_nonneg_left (henv.second v) (by positivity)).trans_eq (by ring))

theorem Envelope.difference (henv : Envelope (pairExponent m H a) b t C g)
    (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 9) (ht : t ≤ m)
    (hg : rankSupport U g) (he : e ∉ U) (hi : i ∉ U) :
    Envelope (pairExponent m H a) b t (12 * ((t:ℝ)/m) * C)
      (fun π => g π * (present π t e - present π t i)) := by
  have hh := (henv.live h hr hb hu ht hg he).sub (henv.live h hr hb hu ht hg hi)
  exact (hh.congr (fun π => (mul_sub _ _ _).symm)).mono (le_of_eq (by ring))

theorem envelope_test (henv : Envelope (pairExponent m H a) b t C g)
    (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 5) (ht : t ≤ m)
    (hg : rankSupport U g) (hs : FreeSwaps U e i f j) :
    Envelope (pairExponent m H a) b t (144 * ((t:ℝ)/m)^2 * C)
      (fun π => g π * signedTest e i f j t π) := by
  let S := insert e (insert i U)
  let g' := fun π => g π * (present π t e - present π t i)
  have hs' : S.card ≤ 9 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ (by omega))))
  have hg' : rankSupport S g' := by
    intro π ρ h
    have hh : ∀ v ∈ U, π.symm v = ρ.symm v := fun v hv => h v (by simp [S,hv])
    simp only [g',hg π ρ hh,present,h e (by simp [S]),h i (by simp [S])]
  have hx := henv.difference h hr hb (by omega) ht hg hs.eu hs.iu
  have hy := hx.difference h hr hb hs' ht hg' (show f ∉ S by
    simp [S,hs.ef.symm,hs.if'.symm,hs.fu]) (show j ∉ S by simp [S,hs.ej.symm,hs.ij.symm,hs.ju])
  exact (hy.congr (fun π => mul_assoc _ _ _)).mono (le_of_eq (by ring))


theorem envelope_one (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (t : ℕ) :
    Envelope (pairExponent m H a) b t 1 (fun _ => 1) := by
  constructor
  · simp [mean_const]
  · intro v
    have hh := exterior_cost_second h hr hb (U:=∅) (g:=fun _ => 1) (by simp)
      (fun _ _ _ => rfl) (fun _ => zero_le_one) (show v ∉ ∅ by simp)
    simp only [one_mul,mean_const,mul_one] at hh
    simp only [abs_one,one_mul,mul_one]
    exact hh.trans (by linarith [costScale_one m t])

theorem envelope_center (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ≤ m) (i : V) :
    Envelope (pairExponent m H a) b t (7*((t:ℝ)/m)) (fun π => centredSite π t i) := by
  let F := pairExponent m H a
  have hh := (envelope_one h hr hb t).live h hr hb (U:=∅) (by simp) ht
    (fun _ _ _ => rfl) (show i ∉ ∅ by simp)
  have hl := hh.first
  simp only [one_mul,abs_of_nonneg (present_nonneg _ _ _),mul_one] at hl
  constructor
  · apply (mean_mono F b (fun π => centred_add π t i)).trans
    rw [mean_add,mean_const]
    unfold F
    linarith
  · intro v
    have hs := hh.second v
    have hp := (envelope_one h hr hb t).second v
    simp only [one_mul,abs_of_nonneg (present_nonneg _ _ _),mul_one,abs_one] at hs hp
    apply (mean_mono F b (fun π => mul_le_mul_of_nonneg_right (centred_add π t i)
      (sq_nonneg (rankCost π v)))).trans
    simp only [add_mul,mean_add,mean_scale]
    unfold F
    linear_combination hs + (t:ℝ)/m * hp

theorem Envelope.total (henv : Envelope F b t C g) (hu : U.card ≤ 5) :
    mean F b (fun π => |g π| * (1 + ∑ v ∈ U, rankCost π v ^ 2)) ≤
      61 * C * costScale m t := by
  have hc := henv.nonneg
  have hs := costScale_nonneg m t
  have hu' : (U.card:ℝ) ≤ 5 := by exact_mod_cast hu
  have h₀ := henv.first.trans (le_mul_of_one_le_right hc (costScale_one m t))
  simp only [mul_add,mul_one,mul_sum,mean_add,mean_sum]
  have h₁ := sum_le_card_nsmul U
    (fun v => mean F b (fun π => |g π| * rankCost π v ^ 2))
    (12 * C * costScale m t) (fun v _ => henv.second v)
  rw [nsmul_eq_mul] at h₁
  apply (add_le_add h₀ (h₁.trans (mul_le_mul_of_nonneg_right hu' (by positivity)))).trans_eq
  ring


end RankTilt
