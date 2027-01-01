module

public import CliqueSubdivisions.LengthWindow
public import CliqueSubdivisions.GrowingRegular
public import CliqueSubdivisions.PivotStepSqrt

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace GrowingPivot.Length


open Bare GrowingPivot.Bracket Pivot

variable {n D R b : ℕ} {α β δ ε : ℝ} {m : Fin (n.choose 2)} {S : EdgeSet n}

def defect (D : ℕ) (δ z : ℝ) (S : EdgeSet n) :=
  Regular z (δ/100) S ∧ ¬ hubs (D+1) 1 S ∧ ¬ Service z δ S

def fail (D b : ℕ) (δ : ℝ) (m : Fin (n.choose 2)) (π : Ordering n) :=
  atStep (hubs D b) π m ∧ defect D δ (stepZ n (m.val+1)) (through π m)

def sites (D : ℕ) (α : ℝ) (n : ℕ) :=
  (Icc 1 (targets α n)) ×ˢ (steps n D (start D α n) (finish D α n))

def fee (D : ℕ) := 16 * (D:ℝ) * (D+1) * 24 * 6

lemma data (h : Bounds D α) (h₀ : 0 < δ) (hδ : δ ≤ 1/16) :
    ∀ᶠ n in atTop, ∀ z : ℝ, saddle D (-α) n ≤ z → z ≤ saddle D (3*α/2) n →
      (∀ S : EdgeSet n, defect D δ z S →
        32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S ∧ ¬ hubs (D+1) 1 S ∧
        2 ≤ coreSurplus S ∧ 2*(coreSize S:ℝ)+coreSurplus S ≤
          24/z*coreSurplus S) ∧
      ∀ m : Fin (n.choose 2), prob (prefixLaw m) (defect D δ z) ≤
        32*(surplusScale n z)^(-δ/3) := by
  apply uniformly h
  intro z hz hs hg
  filter_upwards [conditional_service h₀ hδ hz hs hg,distance_scale h₀ hδ hz hs hg,
    hg.eventually (eventually_ge_atTop 24), hz] with n h₁ h₂ h₃ h₄
  constructor
  · rintro S ⟨hr,hh,_⟩
    obtain ⟨ha,hb,_⟩ := h₂ S hr
    obtain ⟨hh',hu⟩ := volume_ratio hδ h₄ h₃ hr
    exact ⟨ha,hb,hh,hh',hu⟩
  intro m
  have hp : Bare.Law (prefixLaw m) :=
    ⟨fun _ => prob_nonneg uniform_nonneg _,prefix_total m,prefix_const m⟩
  exact (prob_mono hp.nonneg (fun _ h => ⟨h.1,h.2.2⟩)).trans (h₁ _ hp)

lemma step_failure (h : Bounds D α) (h₀ : 0 < δ) (hδ : δ ≤ 1/16)
    (hα : α*32*(D:ℝ) ≤ (D-3)*δ) :
    ∀ᶠ n in atTop, ∀ i ∈ sites D α n,
      prob uniformOrder (fail D i.1 δ i.2) ≤
        fee D / ((n:ℝ)/2 * saddle D (-α) n * ((n:ℝ)^α)^3) := by
  filter_upwards [data h h₀ hδ,eventually_gt_atTop 0] with n hd hn
  have hl : 0 < saddle D (-α) n := saddle_pos hn _ _
  have hp : (0:ℝ) < n := by positivity
  rintro ⟨b,m⟩ hi
  obtain ⟨hb,hm⟩ := mem_product.mp hi
  change b ∈ Icc 1 (targets α n) at hb
  have h₁ : (b:ℝ) ≤ (n:ℝ)^α := (Nat.cast_le.mpr (mem_Icc.mp hb).2).trans (targets_le α n)
  obtain ⟨hz,hs⟩ := stepZ_range hn hm
  have hx := hl.trans hz
  obtain ⟨hf,hp'⟩ := hd _ hz.le hs
  have hstep := step_sqrt (b := b) m _ h.degree
    (div_nonneg (by norm_num) hx.le : (0:ℝ) ≤ 24/stepZ n (m.val+1)) hf
  change prob uniformOrder (fail D b δ m) ≤ _
  have he : (n:ℝ)/2 ≤ (m.val:ℝ)+1 := by
    rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast (step_pos hn (location_pos hn D _) hm).le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)/2)
  refine (mul_le_mul_of_nonneg_right he (prob_nonneg uniform_nonneg _)).trans
    (hstep.trans ?_)
  have h₂ := (Real.sqrt_le_sqrt (hp' m)).trans (scale_sqrt h h₀ hδ hα hn hz.le)
  have h₃ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 24) hl hz.le
  refine le_trans (b := (16:ℝ) *
    ((n:ℝ)^α * D * ((D:ℝ)+1) * (24/saddle D (-α) n)) * (6/((n:ℝ)^α)^4)) ?_ ?_
  · push_cast
    gcongr
  unfold fee
  apply le_of_eq
  field_simp

lemma fees (h : Bounds D α) (h₀ : 0 < δ) (hδ : δ ≤ 1/16)
    (hα : α*32*(D:ℝ) ≤ (D-3)*δ) :
    ∀ᶠ n in atTop,
      ∑ i ∈ sites D α n, prob uniformOrder (fail D i.1 δ i.2) ≤ fee D / (n:ℝ)^α := by
  filter_upwards [step_failure h h₀ hδ hα, eventually_gt_atTop 0] with n hs hn
  have hl : 0 < saddle D (-α) n := saddle_pos hn _ _
  have hp : (0:ℝ) < n := by positivity
  have hf : 0 ≤ fee D := by unfold fee; positivity
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,nsmul_eq_mul,sites,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (targets_le α n) (span_bound h hn)
    (Nat.cast_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
  field_simp

end GrowingPivot.Length
end CliqueSubdivisions
