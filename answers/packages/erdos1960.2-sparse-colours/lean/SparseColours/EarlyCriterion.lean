module

public import SparseColours.EarlyPositive
public import SparseColours.Obstruction
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Early

open SparseColours.Occ
open Real (exp sqrt)

variable {n m q r j Γ R : ℕ} [NeZero q]

open Topology
open Real (log)

private lemma small_ratio (K : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 0 ≤ x → x < ε →
      K*x < 1/8 ∧ -d/2 < K*(x*log x) := by
  have h₁ : Tendsto (fun x : ℝ => K*x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(K:ℝ))).mul (tendsto_id (x:=𝓝 (0:ℝ)))
  have h₂ : Tendsto (fun x : ℝ => K*(x*log x)) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto (0:ℝ)).const_mul (K:ℝ)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    ((h₁.eventually_lt_const (by norm_num : (0:ℝ) < 1/8)).and
      (h₂.eventually_const_lt (by linarith : -d/2 < 0)))
  exact ⟨ε,hε,fun x hx hx' => h (by simpa [Real.dist_eq,abs_of_nonneg hx])⟩

private lemma impossible {K : ℕ} {c C w b : ℝ} (hn : 0 < (n:ℝ)) (hc : 0 < c)
    (hC : 0 < C) (hb : 0 < b) (hw : b*n ≤ w) (hl : log C < c*b^2/2*n)
    (hsmall : - (c*b^2)/2 < K * ((((r:ℝ)+1)/n)*log (((r:ℝ)+1)/n)))
    (h : (((r:ℝ)+1)/n)^(K*(r+1)) ≤ C * exp (-c*w^2/n)) : False := by
  let x := ((r:ℝ)+1)/n
  have hx : 0 < x := by unfold x; positivity
  have he := Real.log_le_log (pow_pos hx _) h
  rw [Real.log_pow,Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at he
  push_cast at he
  have hv : (K:ℝ) * (x * log x) * n = K*(r+1)*log x := by
    have hh : x*n = (r:ℝ)+1 := div_mul_cancel₀ _ hn.ne'
    calc
      _ = (K:ℝ)*(x*n)*log x := by ring
      _ = _ := by rw [hh]
  have h₀ : -c*w^2/n ≤ -c*b^2*n := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hc.le]
  have h₁ := mul_lt_mul_of_pos_right hsmall hn
  change _ < K * (x * log x) * n at h₁
  linarith only [h₁,hv,h₀,hl,he]

private lemma grows {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, t < a*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (t/a))]
    with n h
  exact (div_lt_iff₀' ha).mp h

private lemma necessary (hq : 3 ≤ q) (R : ℕ) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop, r n ≤ R*n) (hg : GaussianEarly q r) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, a*n ≤ r n := by
  obtain ⟨c,C,δ,hc,hC,hδ,h⟩ := hg
  obtain ⟨Γ,B,_,hv⟩ := enclosures hq R
  obtain ⟨K,_,hk⟩ := concentrated_subgraph q hq
  let b := min (δ/2) (1/8)
  have hb : 0 < b := by unfold b; positivity
  have hb' : 0 < δ - b := by linarith only [hδ,show b ≤ δ/2 from min_le_left _ _]
  have hd : 0 < c*b^2 := by positivity
  obtain ⟨ε,hε,hsmall⟩ := small_ratio K hd
  have hε' : 0 < ε/2 := by positivity
  refine ⟨ε/2,hε',?_⟩
  filter_upwards [hr,hv,hk,h,grows hε' 1,grows hb' 1,
    grows (half_pos hd) (log C),eventually_ge_atTop 8] with n hrn hl h₀ h₁ h₂ h₃ h₄ hn
  by_contra! hneg
  have hp : 0 < (n:ℝ) := by positivity
  have hp' : (8:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hK,hs⟩ := hsmall (((r n:ℝ)+1)/n) (by positivity)
    ((div_lt_iff₀ hp).mpr (by linarith only [hneg,h₂]))
  rw [← mul_div_assoc,div_lt_iff₀ hp] at hK
  have hh := hl (r n) hrn
  have hu := hh.upper
  have hw := hh.lower
  have hf := hh.full
  rw [Fintype.card_fin] at hu hw
  rw [lengthAll,Fintype.card_fin] at hf
  let μ := meanAt q n (r n)
  let m := ⌊μ-b*n⌋₊
  have h₅ : b*n ≤ 1/8*(n:ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
  have h₆ : 0 ≤ μ-b*n := by unfold μ; linarith only [hw,h₅,hp]
  have hm : (m:ℝ) ≤ μ-b*n := Nat.floor_le h₆
  have hm' : μ-b*n < m+1 := Nat.lt_floor_add_one _
  have hmμ : (m:ℝ) ≤ μ := by linarith only [hm,mul_pos hb hp]
  have hd' : μ-m ≤ δ*n := by linarith only [h₃,hm']
  have hmΓ : m ≤ Γ*n := by
    unfold μ at hmμ
    exact_mod_cast (show (m:ℝ) ≤ (Γ:ℝ)*n by linarith only [hu,hmμ,hp])
  have hmK : K*(r n+1) ≤ m := by
    change 3*(n:ℝ)/8 ≤ μ at hw
    exact_mod_cast (show K*((r n:ℝ)+1) ≤ (m:ℝ) by linarith only [hK,hw,hm',h₅,hp'])
  have hnK : K*(r n+1) ≤ n := by
    exact_mod_cast (show K*((r n:ℝ)+1) ≤ (n:ℝ) by linarith only [hK,hp])
  exact impossible hp hc hC hb (show b*n ≤ μ-m by linarith only [hm]) h₄ hs
    ((h₀ _ _ hmK (hmΓ.trans hf.le) hnK).trans (h₁ m hmμ hd'))


theorem early_law : EarlyLaw where
  upper := budget_tail
  obstruction := concentrated_subgraph
  positive_budget := positive_budget
  criterion q _ hq R r hr := by
    refine ⟨necessary hq R hr, ?_⟩
    rintro ⟨a,ha,hh⟩
    obtain ⟨c,C,hc,hC,h⟩ := positive_budget q hq R ha
    refine ⟨c,C,1,hc,hC,one_pos,?_⟩
    filter_upwards [h,hh,hr] with n h₁ h₂ h₃
    intro m hm _
    exact (le_max_left _ _).trans (h₁ _ h₂ h₃ _ hm)


end SparseColours.Early
