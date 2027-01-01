module

public import CliqueSubdivisions.GrowingBracket
public import CliqueSubdivisions.BareRouting

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace GrowingPivot.Length


open Bare GrowingPivot.Bracket Pivot

variable {n D R b : ℕ} {α β δ ε : ℝ} {m : Fin (n.choose 2)} {S : EdgeSet n}

def AllSteps (D : ℕ) (α : ℝ) (π : Ordering n) :=
  ∀ b : ℕ, 0 < b → b ≤ targets α n →
    ∃ m ∈ steps n D (start D α n) (finish D α n), arrives (hubs D b) π (m.val+1)

/-- The auxiliary endpoints lie strictly inside the window. -/
lemma endpoints (h : Bounds D α) (hb : β = 4*α/5) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1-4*ε ≤ prob uniformOrder (AllSteps (n := n) D α) := by
  have h₀ := h.pos
  have hβ : Bounds D β := ⟨h.degree, by rw [hb]; positivity,
    le_trans (by linarith only [h₀,hb] : β ≤ α) h.upper⟩
  have hf : α < exponent D (3*β/2) D := by
    rw [exponent,div_mul_cancel₀ _ h.positive.ne']
    linarith only [hb,h₀]
  have hlate := count_many hβ.late h.degree hβ.cap h.pos hf (targets α) (by
    intro n
    exact (targets_le α n).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hi := smaller (div_lt_div_of_pos_right
    (by linarith only [h₀,hb] : -α < -β) h.positive) 2
  have hj := smaller (div_lt_div_of_pos_right
    (by linarith only [h₀,hb] : 3*β/2 < 3*α/2) h.positive) 2
  filter_upwards [eventually_gt_atTop 0,hi,hj,
    (count_rare hβ.early h.degree hβ.small_degree).eventually_le_const hε,
    hlate.eventually_const_le (sub_lt_self 1 hε),
    hβ.early.deviation hε,hβ.late.deviation hε] with n hn hi hj hl hr h₁ h₂
  let A : EdgeSet n → Prop := fun S => ¬ hubs D 1 S
  let B : EdgeSet n → Prop := hubs D (targets α n)
  have he := prefix_bound D (-β) (start D β n) A
  have hh := prefix_bound D (3*β/2) (finish D β n) B
  have ha : start D α n ≤ start D β n / 2 := by
    unfold start location; linarith only [hi]
  have hc : 2*finish D β n ≤ finish D α n := by
    unfold finish location; linarith only [hj]
  have hsub : prob uniformOrder (observe D (start D β n) A) ≤
      prob uniformOrder (AllSteps (n := n) D α) +
        prob uniformOrder (fun π => ¬ observe D (finish D β n) B π) := by
    refine prob_add uniform_nonneg ?_
    rintro π ⟨i,hi,hx⟩ hm ⟨j,hj,hy⟩
    apply hm
    intro b h₃ h₄
    have ht : ∃ t, hubs D b (reveal π t) := ⟨j,h₄.trans hy⟩
    let t := Nat.find ht
    have hf : arrives (hubs D b) π t := ⟨Nat.find_spec ht,fun _ hu => Nat.find_min ht hu⟩
    have ht₀ : i < t := by
      by_contra! he'
      exact hx (hubs_mono _ _ (reveal_mono π he') (Nat.le_trans h₃ hf.1))
    have ht₁ : t ≤ j := Nat.find_min' ht (h₄.trans hy)
    have ht₂ : t ≤ n.choose 2 := by
      by_contra! ht'
      apply hf.2 _ ht'
      rw [reveal_full _ _ le_rfl,← reveal_full π t ht'.le]
      exact hf.1
    let m : Fin (n.choose 2) := ⟨t-1,by omega⟩
    have hm : m.val+1 = t := by dsimp [m];omega
    refine ⟨m,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [hm]; exact hf⟩
    rw [hm]
    refine ⟨lt_trans ?_ (rescaled_strict hn D (Nat.cast_lt.mpr ht₀)),
      (rescaled_strict hn D).monotone (Nat.cast_le.mpr ht₁) |>.trans ?_⟩
    · linarith only [ha,(abs_lt.mp hi).1]
    have hs : 0 < finish D β n := location_pos hn _ _
    linarith only [hc,(abs_lt.mp hj).2,hs]
  rw [prob_not (uniform_sum _)] at hsub
  unfold A at he hsub
  unfold B at hh hsub
  rw [prob_not (weights_sum _ _ _)] at he
  simp only [start,finish] at he hh hsub
  linarith only [hsub,he,hh,h₁,h₂,hl,hr]

theorem capture (h : Bounds D α) :
    Tendsto (fun n => prob uniformOrder (AllSteps (n := n) D α)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    filter_upwards [endpoints h rfl (by linarith only [hy] : 0 < (1-y)/8)]
      with n hn
    linarith only [hn,hy]
  intro y hy
  exact Eventually.of_forall fun _ => (prob_one uniform_nonneg (uniform_sum _) _).trans_lt hy

/-- Uniform application of a sequential estimate throughout the deterministic window. -/
lemma uniformly (h : Bounds D α) (F : ℕ → ℝ → Prop)
    (H : ∀ z : ℕ → ℝ, (∀ᶠ n in atTop, 0 < z n) → Tendsto z atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop → ∀ᶠ n in atTop, F n (z n)) :
    ∀ᶠ n in atTop, ∀ z : ℝ, saddle D (-α) n ≤ z → z ≤ saddle D (3*α/2) n → F n z := by
  let bad (n : ℕ) := ∃ z : ℝ, saddle D (-α) n ≤ z ∧ z ≤ saddle D (3*α/2) n ∧ ¬F n z
  let x (n : ℕ) := if hb : bad n then hb.choose else saddle D (-α) n
  have hl (n : ℕ) : saddle D (-α) n ≤ x n := by
    unfold x
    split
    · rename_i hb; exact hb.choose_spec.1
    exact le_rfl
  have hp := (eventually_pos D (-α)).mono fun n hn => hn.trans_le (hl n)
  have hs := h.early.zero
  have hu := hs.max h.late.zero
  rw [max_self] at hu
  have ht : Tendsto x atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hs hu hl (fun n => by
      unfold x
      split
      · rename_i hb; exact le_max_of_le_right hb.choose_spec.2.1
      exact le_max_left _ _)
  have hg : Tendsto (fun n : ℕ => (n:ℝ)*x n^3) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (Forest.grows h.early.fast)
    filter_upwards [eventually_pos D (-α)] with n hn
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le (hl n) _) (Nat.cast_nonneg _)
  filter_upwards [H x hp ht hg] with n hn
  intro z h₀ h₁
  by_contra hf
  have hb : bad n := ⟨z,h₀,h₁,hf⟩
  unfold x at hn
  rw [dite_eq_left hb] at hn
  exact hb.choose_spec.2.2 hn

end GrowingPivot.Length
end CliqueSubdivisions
