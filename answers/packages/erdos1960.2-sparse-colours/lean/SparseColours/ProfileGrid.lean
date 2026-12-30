module

public import SparseColours.ProfileDefs

/-! Increment and remainder estimates on a uniform mesh. -/

@[expose] public section
open Set
noncomputable section

namespace SparseColours.Profiles

variable {a b i k : ℕ} {s M : ℝ} {P : ℕ → ℝ}

/-- The scaling turns a unit shift of the index into a step of length 1/s. -/
def grid (P : ℕ → ℝ) (s : ℝ) (k i : ℕ) : ℝ :=
  s ^ k * (fwdDiff 1)^[k] P i

lemma grid_step (hs : 0 < s) :
    grid P s k (i+1) - grid P s k i = grid P s (k+1) i / s := by
  unfold grid
  rw [Function.iterate_succ_apply', fwdDiff, pow_succ]
  field_simp

private lemma telescope_ordered {g : ℕ → ℝ} (hab : a ≤ b)
    (h : ∀ i ∈ uIcc a b, |g (i+1) - g i| ≤ M) :
    |g b - g a| ≤ M * |(b:ℝ) - a| := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hb : b ∈ uIcc a (b+1) := mem_uIcc_of_le hab (by omega)
    have hba : (a:ℝ) ≤ b := by exact_mod_cast hab
    have hi := ih fun i hi => h i (uIcc_subset_uIcc_left hb hi)
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ (↑(b+1 : ℕ):ℝ) by
      exact_mod_cast (show a ≤ b+1 by omega))), Nat.cast_succ]
    exact (abs_sub_le _ (g b) _).trans ((add_le_add (h b hb) hi).trans_eq (by ring))

private lemma telescope {g : ℕ → ℝ} (h : ∀ i ∈ uIcc a b, |g (i+1) - g i| ≤ M) :
    |g b - g a| ≤ M * |(b:ℝ) - a| := by
  rcases le_total a b with hab|hba
  · exact telescope_ordered hab h
  · rw [uIcc_comm] at h
    rw [abs_sub_comm (g b), abs_sub_comm (b:ℝ)]
    exact telescope_ordered hba h

private lemma displacement (hi : i ∈ uIcc a b) :
    |(i:ℝ) - a| ≤ |(b:ℝ) - a| := by
  rcases mem_uIcc.mp hi with ⟨ha,hb⟩|⟨hb,ha⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ha))]
    exact (sub_le_sub_right (Nat.cast_le.mpr hb) _).trans (le_abs_self _)
  · rw [abs_sub_comm (i:ℝ), abs_sub_comm (b:ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ha))]
    exact (sub_le_sub_left (Nat.cast_le.mpr hb) _).trans (le_abs_self _)

lemma grid_increment (hs : 0 < s) (h : ∀ i ∈ uIcc a b, |grid P s (k+1) i| ≤ M) :
    |grid P s k b - grid P s k a| ≤ M * |((b:ℝ) - a) / s| := by
  have hu : ∀ i ∈ uIcc a b, |grid P s k (i+1) - grid P s k i| ≤ M / s := by
    intro i hi
    rw [grid_step hs, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (h i hi) hs.le
  rw [abs_div, abs_of_pos hs]
  exact (telescope hu).trans_eq (by ring)

lemma grid_remainder (hs : 0 < s) (hM : 0 ≤ M)
    (h : ∀ i ∈ uIcc a b, |grid P s (k+2) i| ≤ M) :
    |grid P s k b - grid P s k a - ((b:ℝ) - a) / s * grid P s (k+1) a| ≤
      M * (((b:ℝ) - a) / s)^2 := by
  let g (i : ℕ) := grid P s k i - ((i:ℝ) - a) / s * grid P s (k+1) a
  have hu : ∀ i ∈ uIcc a b, |g (i+1) - g i| ≤ M * (|(b:ℝ) - a| / s) / s := by
    intro i hi
    have he : g (i+1) - g i = (grid P s (k+1) i - grid P s (k+1) a) / s := by
      dsimp [g]
      rw [Nat.cast_succ, show grid P s k (i+1) =
        grid P s (k+1) i / s + grid P s k i from (sub_eq_iff_eq_add.mp (grid_step hs))]
      ring
    have hh := grid_increment (P:=P) (k:=k+1) (a:=a) (b:=i) hs
      (fun j hj => h j (uIcc_subset_uIcc_left hi hj))
    rw [he, abs_div, abs_of_pos hs]
    rw [abs_div, abs_of_pos hs] at hh
    exact div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (displacement hi) hs.le) hM)) hs.le
  have he : g b - g a = grid P s k b - grid P s k a -
      ((b:ℝ) - a) / s * grid P s (k+1) a := by dsimp [g]; ring
  rw [← he]
  refine (telescope hu).trans_eq ?_
  rw [div_pow, ← sq_abs ((b:ℝ) - a)]
  ring

end SparseColours.Profiles
