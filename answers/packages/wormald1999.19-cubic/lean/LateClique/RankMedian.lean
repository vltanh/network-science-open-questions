module

public import LateClique.TimingDefs
public import LateClique.CubicConstant
public import LateClique.RankAsymptotic

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

namespace Cubic

/-- A terminal test supported on the full missing edge set only. -/
def point : Row ℕ := ⟨0,0,0,0,0,0,0,0,10^12⟩

lemma point_value (j : ℕ) : value j point.real = 10^12 * scaled E j := by
  have hz (U : EdgeSet 4) (hu : U ∈ E.powerset.erase E) :
      point.real.weight U * tailProb E U j = 0 := by
    obtain ⟨hne,hU⟩ := mem_erase.mp hu
    have hs := mem_powerset.mp hU
    have he := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩)
    rw [card_E] at he
    rw [Row.weight,Row.real,Row.get_map]
    have h : point.get #U #(support U) = 0 := by
      have hh : #U = 0 ∨ #U = 1 ∨ #U = 2 ∨ #U = 3 ∨ #U = 4 ∨ #U = 5 := by omega
      rcases hh with h|h|h|h|h|h <;> simp [h,point,Row.get]
    rw [h,Nat.cast_zero,zero_mul]
  rw [value,← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl E)),sum_eq_zero hz,zero_add,
    Row.weight,card_E,Row.real,Row.get_map,scaled]
  change _ * (((10^12:ℕ):ℝ) * _) = _
  push_cast
  ring

lemma point_bounds (j : ℕ) :
    24 * (tally (back false j point):ℝ) ≤ 10^12 * scaled E j ∧
    10^12 * scaled E j ≤ 24 * (tally (back true j point):ℝ) := by
  rw [← point_value]
  exact ⟨early false j point,early true j point⟩

lemma rank_interval (j a b : ℕ)
    (hl : a * 3 * 74310320052978 < 48 * 10^5 * tally (back false j point))
    (hu : 48 * 10^5 * tally (back true j point) < b * 3 * 74310320052973) :
    (a:ℝ) / 10^5 < rankCDF E j ∧ rankCDF E j < (b:ℝ) / 10^5 := by
  have hn := normalizer_pos (by decide) (by decide) target
  obtain ⟨L,hL,hc,hc',_⟩ := cubicConstant
  have hR : normalizer E = 3/2 * regularConstant 3 L := by
    rw [normalizer_agrees (by decide) (by decide) target hL]
    norm_num [regularConstant,Nat.factorial]
    ring
  have hl' : (a:ℝ) * 3 * 74310320052978 < 48 * 10^5 * (tally (back false j point):ℝ) := by
    exact_mod_cast hl
  have hu' : (48:ℝ) * 10^5 * (tally (back true j point):ℝ) < (b:ℝ) * 3 * 74310320052973 := by
    exact_mod_cast hu
  obtain ⟨h1,h2⟩ := point_bounds j
  rw [rankCDF,lt_div_iff₀ hn,div_lt_iff₀ hn,hR]
  constructor
  · linarith only [h1,hl',mul_le_mul_of_nonneg_left hc'.le (Nat.cast_nonneg (α:=ℝ) a)]
  linarith only [h2,hu',mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg (α:=ℝ) b)]

lemma rank_zero {L : ℝ}
    (hL : Filter.Tendsto (fun j : ℕ => (j:ℝ)^4 * tailProb E E j)
      Filter.atTop (nhds L)) :
    rankCDF E 0 = 16 / regularConstant 3 L := by
  rw [rankCDF,normalizer_agrees (by decide) (by decide) target hL,
    scaled,rising_start,start_full (Subset.refl _)]
  norm_num [regularConstant,Nat.factorial,div_eq_mul_inv]
  ring

end Cubic

end LateClique
