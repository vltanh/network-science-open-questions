module

public import LateClique.MacroCost

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}
variable {δ η ε κ : ℝ}

open Filter

lemma cut_decreasing (d n : ℕ) {η η' : ℝ} (h : η' ≤ η) :
    process (V:=Fin n) d (emptyCut η) ≤ process (V:=Fin n) d (emptyCut η') := by
  apply run_mono
  intro G
  unfold indicator
  split
  · rename_i he
    obtain ⟨S,h₁,h₂,h₃⟩ := he
    have hh := mul_le_mul_of_nonneg_right h
      (show 0 ≤ (Fintype.card (Fin n):ℝ) by positivity)
    rw [ite_eq_left (show emptyCut η' G from ⟨S,hh.trans h₁,hh.trans h₂,h₃⟩)]
  split <;> norm_num

lemma macro_bounded (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (hη : 0 < η) (hu : η ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      process (V := Fin n) d (emptyCut η) ≤ Real.exp (-c*n) := by
  have hd₁ : 1 ≤ d := by omega
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨ρ,α,hρ,hh,hα,hm,hc⟩ := mixing_parameters hd₂ hη hu
  let ε := (η*exp (-2*ρ*d)*α/16)/100
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : η*exp (-2*ρ*d)*α/16 = 100*ε := by unfold ε; ring
  let κ := ε/(2*d*d)
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ' : κ*(2*d*d) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨b,hb,hb'⟩ := choose_block hκ
  have hδ : 0 < ε/d := by positivity
  obtain ⟨W,hw⟩ := slack_exists d b hδ
  let D := 2*d*W+1
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventual_linear 8 hη,eventual_linear 2 hα,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*ρ),
    eventual_linear D hη,eventual_linear (((2:ℝ)^D)^2) hε,
    eventual_linear 1 hε,eventually_ge_atTop b,eventually_ge_atTop D]
    with n h₁ h₂ hn h₃ h₄ h₅ h₆ h₇
  let L := d*n/2-d*W
  have hn' := hb.trans_le h₆
  have h₈ : 3*n ≤ d*n := Nat.mul_le_mul_right _ hd
  have h₉ : 2*d*W = d*W+d*W := by ring
  have hD : D = 2*d*W+1 := rfl
  have hL : 2*L+2*d*W ≤ d*n := by unfold L; omega
  have hL' : 2*L ≤ d*n := by omega
  have hl : n ≤ 2*L := by unfold L; omega
  have hskip : d*n-2*L ≤ D := by unfold L; omega
  have hs := ((Nat.cast_le (α:=ℝ)).mpr hskip).trans h₃
  obtain ⟨r,J,hmix⟩ := mixing_window hd₂ hρ hη hu hh hα hm hc hn h₁ h₂ hL' hl b
  have hcut := block_cut hd hmix hb hn' hs (by positivity) (by positivity)
    (threshold_cost hskip h₄)
  rw [hε'] at hcut
  have hmass := block_cost hd₁ h₆ hL' hκ hb'
  rw [hκ'] at hmass
  refine (compare_cut hn' hd₁ hb hδ hw hL η).trans
    ((mul_le_mul_of_nonneg_left hcut (Real.exp_pos _).le).trans ?_)
  exact macro_cost h₅ (by positivity) (by positivity)
    (likelihood_cost hd₁ hε hL') hmass ((profile_cost hd₁ _ _).trans hmass)

/-- Exponential exclusion of a cut with both sides of positive density. See `prop:macro`. -/
theorem macroscopic (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      process (V := Fin n) d (emptyCut η) ≤ Real.exp (-c*n) := by
  obtain ⟨c,hc,h⟩ := macro_bounded d hd (min η 1) (by positivity) (min_le_right _ _)
  exact ⟨c,hc,h.mono fun n hh => (cut_decreasing d n (min_le_left _ _)).trans hh⟩

end LateClique
