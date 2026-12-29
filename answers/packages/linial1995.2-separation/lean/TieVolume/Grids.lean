module

public import TieVolume.Holes

@[expose] public section
open MeasureTheory Finset
open scoped Classical
noncomputable section

namespace TieVolume

variable {d k l : ℕ}

private def covers (c : Fin (d+1)) (u : ℝ) :=
  ∃ z : ℤ, (c.val : ℝ) + (d+1 : ℝ) * z ≤ u ∧ u ≤ (c.val : ℝ) + (d+1 : ℝ) * z + d

private theorem excluded {c : Fin (d+1)} {u : ℝ} (h : ¬ covers c u) :
    ∃ z : ℤ, ((c.val : ℤ) + ((d : ℤ)+1) * z : ℤ) - (1 : ℝ) < u ∧
      u < ((c.val : ℤ) + ((d : ℤ)+1) * z : ℤ) := by
  let y := (u-c.val)/((d : ℝ)+1)
  let a := ⌊y⌋
  have hp : 0 < (d : ℝ)+1 := by positivity
  have ha := (le_div_iff₀ hp).mp (show (a : ℝ) ≤ (u-c.val)/((d : ℝ)+1) from Int.floor_le y)
  have hb := (div_lt_iff₀ hp).mp (show (u-c.val)/((d : ℝ)+1) < (a : ℝ)+1 from Int.lt_floor_add_one y)
  have hlow : (c.val : ℝ) + (d+1 : ℝ) * a ≤ u := by linarith
  have hh : (c.val : ℝ) + (d+1 : ℝ) * a + d < u :=
    lt_of_not_ge fun e => h ⟨a, hlow, e⟩
  refine ⟨a+1, ?_⟩
  push_cast
  constructor <;> linarith

private theorem unique {c b : Fin (d+1)} {u : ℝ}
    (h : ¬ covers c u) (g : ¬ covers b u) : c = b := by
  obtain ⟨z, hz, hz'⟩ := excluded h
  obtain ⟨w, hw, hw'⟩ := excluded g
  let A : ℤ := (c.val : ℤ) + ((d : ℤ)+1)*z
  let B : ℤ := (b.val : ℤ) + ((d : ℤ)+1)*w
  have he : A = B := by
    have ha : (A : ℝ) < B+1 := by unfold A B; linarith
    have hb : (B : ℝ) < A+1 := by unfold A B; linarith
    have ha' : A < B+1 := by exact_mod_cast ha
    have hb' : B < A+1 := by exact_mod_cast hb
    omega
  have hc : (c.val : ℤ) < (d : ℤ)+1 := by omega
  have hb : (b.val : ℤ) < (d : ℤ)+1 := by omega
  unfold A B at he
  rcases lt_trichotomy z w with h|h|h
  · have hh : z+1 ≤ w := by omega
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (d : ℤ)+1 by omega)]
  · rw [h] at he
    omega
  · have hh : w+1 ≤ z := by omega
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (d : ℤ)+1 by omega)]

private theorem tiled (x : Coord d) : ∃ c a, x ∈ tile d c a := by
  by_cases h : ∃ c : Fin (d+1), ∀ i, covers c ((d : ℝ)*x i)
  · obtain ⟨c, hc⟩ := h
    unfold covers at hc
    choose a ha using hc
    exact ⟨c, a, ha⟩
  push Not at h
  choose f hf using h
  obtain ⟨b,c,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact False.elim (hne (unique (hf b) (he.symm ▸ hf c)))

private theorem gap (hd : 0 < d) {x y : Coord d} {c : Fin (d+1)} {a b : Fin d → ℤ}
    (hx : x ∈ tile d c a) (hy : y ∈ tile d c b) {i} (hi : a i < b i) :
    1 / (d : ℝ) ≤ dist x y := by
  have h : (a i : ℝ)+1 ≤ b i := by exact_mod_cast (show a i+1 ≤ b i by omega)
  have hh : 1 / (d : ℝ) ≤ y i - x i := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < d)]
    nlinarith [(hx i).2, (hy i).1,
      mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ d+1 by positivity)]
  rw [dist_comm, dist_eq_norm]
  apply le_trans _ (norm_le_pi_norm (y-x) i)
  rw [Real.norm_eq_abs]
  exact hh.trans (le_abs_self _)

/-- Diagonally shifted closed grids attain separation reciprocal to dimension. See `thm:grids`. -/
theorem grids (d : ℕ) (hd : 0 < d) :
    (∀ x : Coord d, ∃ c a, x ∈ tile d c a) ∧
    (∀ c a, IsCompact (tile d c a)) ∧
    (∀ c a, ∀ x ∈ tile d c a, ∀ y ∈ tile d c a, dist x y ≤ 1) ∧
    ∀ c a b, a ≠ b → ∀ x ∈ tile d c a, ∀ y ∈ tile d c b, 1 / (d : ℝ) ≤ dist x y := by
  have hp : (0 : ℝ) < d := by positivity
  refine ⟨tiled, ?_, ?_, ?_⟩
  · intro c a
    let f := fun i => ((c.val : ℝ) + (d+1 : ℝ)*a i) / d
    let g := fun i => ((c.val : ℝ) + (d+1 : ℝ)*a i + d) / d
    have he : tile d c a = Set.Icc f g := by
      ext x
      simp only [tile, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, f, g,
        div_le_iff₀ hp, le_div_iff₀ hp, mul_comm (d : ℝ), forall_and]
    rw [he]
    exact isCompact_Icc
  · intro c a x hx y hy
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ hp
      nlinarith [(hx i).1, (hy i).2]
    · apply le_of_mul_le_mul_left _ hp
      nlinarith [(hx i).2, (hy i).1]
  · intro c a b h x hx y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rcases lt_or_gt_of_ne hi with he|he
    · exact gap hd hx hy he
    · rw [dist_comm]
      exact gap hd hy hx he

end TieVolume
