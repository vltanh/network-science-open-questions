module

public import LateClique.NumericPolynomial
public import LateClique.NumericPrefix

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace LateClique.Cubic

/-- Common denominator for all classes, as a function of the offset. -/
def window (x : ℕ) : ℝ := ∏ i ∈ range 10, ((x:ℝ)+257+i)

def scale (x : ℕ) := window 0 / window x

lemma window_pos (x : ℕ) : 0 < window x := prod_pos (fun _ _ => by positivity)

lemma scale_pos (x : ℕ) : 0 < scale x := div_pos (window_pos _) (window_pos _)

lemma scale_zero : scale 0 = 1 := div_self (window_pos _).ne'

lemma window_next (x : ℕ) :
    window (x+1) * ((x:ℝ)+257) = window x * ((x:ℝ)+267) := by
  have h := (prod_range_succ' (fun i => (x:ℝ)+257+i) 10).symm.trans
    (prod_range_succ _ _)
  have hs (i : ℕ) : (x:ℝ)+257+((i+1:ℕ):ℝ) = ((x+1:ℕ):ℝ)+257+i := by
    push_cast
    ring
  simp only [hs,Nat.cast_zero,add_zero,Nat.cast_ofNat] at h
  rw [show (x:ℝ)+267 = x+257+10 by ring]
  exact h

lemma scale_next (x : ℕ) :
    ((x:ℝ)+267) * scale (x+1) = ((x:ℝ)+257) * scale x := by
  have hw := window_next x
  have h₀ := window_pos 0
  have h₁ := window_pos x
  have h₂ := window_pos (x+1)
  unfold scale
  field_simp
  linarith

lemma scale_growth (x : ℕ) :
    scale x * ((x:ℝ)+256)^10 ≤ window 0 := by
  have he : ((x:ℝ)+256)^10 ≤ window x := by
    simpa only [window,prod_const,card_range] using
      (prod_le_prod₀ (s := range 10) (f := fun _ => (x:ℝ)+256)
        (g := fun i : ℕ => (x:ℝ)+257+i) (fun _ _ => by positivity)
        (fun i _ => by linarith [Nat.cast_nonneg (α:=ℝ) i]))
  refine (mul_le_mul_of_nonneg_left he (scale_pos _).le).trans ?_
  rw [scale, div_mul_cancel₀ _ (window_pos x).ne']

def Row.polyParents (f : Row Poly) : Row Poly :=
  ⟨smul 6 f.single, plus (smul 4 f.wedge) f.matching, plus (smul 3 f.spanning) f.triangle,
    smul 4 f.spanning, smul 3 f.four, smul 3 f.four, smul 2 f.five, f.full, []⟩

/-- The denominator is normalized so the constant coefficients give the weights at 256. -/
def weights (f : Row Poly) (x : ℕ) : Row ℝ :=
  f.map (fun p => val x p * scale x)

def start (f : Row Poly) : Row ℕ := f.map (fun p => p.headD 0)

lemma weights_zero (f : Row Poly) : weights f 0 = (start f).real := by
  simp [weights, start, Row.real, Row.map, scale_zero, val_zero]

lemma weights_parents (f : Row Poly) (x : ℕ) :
    (weights f x).parents = weights f.polyParents x := by
  simp only [weights, Row.parents, Row.map, Row.polyParents, val_smul,
    val_add,val,zero_mul,Nat.cast_ofNat,add_mul,mul_assoc]

def comparison (up : Bool) (f : Row Poly) : Prop :=
  ∀ e a, Shape e a → test up e a (f.get e a) (f.polyParents.get e a) = true

lemma weight_step {up : Bool} {f : Row Poly} {e a : ℕ}
    (h : test up e a (f.get e a) (f.polyParents.get e a) = true) (x : ℕ) :
    bound up (D (x+257) e a * (weights f x).get e a)
      (D (x+257) 6 4 * (weights f (x+1)).get e a + (weights f x).parents.get e a) := by
  have ht := (test_bound h x).mul (scale_pos x).le
  rw [weights_parents]
  simp only [weights,Row.get_map,Nat.cast_add,Nat.cast_one]
  apply bound.cancel (show 0 < (x:ℝ)+267 by positivity)
  rw [mul_add, ← mul_assoc _ _ (scale (x+1)), mul_left_comm _ _ (scale (x+1)), scale_next]
  convert ht using 1 <;> ring

/-- An exact comparison at the top fixes its weight at its value at the cutoff. -/
lemma full_weight {f : Row Poly} (h : ∀ up, test up 6 4 f.full [] = true) (x : ℕ) :
    (weights f x).full = ((start f).full:ℝ) := by
  induction x with
  | zero => rw [weights_zero]; rfl
  | succ x ih =>
    have hb (up : Bool) : bound up (weights f x).full (weights f (x+1)).full := by
      have ht := weight_step (f:=f) (e:=6) (a:=4) (up:=up) (h up) x
      change bound up (D _ 6 4 * (weights f x).full)
        (D _ 6 4 * (weights f (x+1)).full + 0) at ht
      rw [add_zero] at ht
      exact bound.cancel (top_D _ ▸ pair_pos (by omega : 1 ≤ x+257) E E) ht
    exact (le_antisymm (show (weights f (x+1)).full ≤ (weights f x).full from hb true)
      (hb false)).trans ih

/-- The finite recurrence and the polynomial inequalities give a comparison at every later time. -/
lemma comparison_bound {up : Bool} {f : Row Poly} (h : comparison up f) (x : ℕ) :
    bound up (24 * tally (back up 256 (start f))) (value (x+256) (weights f x)) := by
  induction x with
  | zero =>
    rw [weights_zero]
    exact early up 256 (start f)
  | succ x ih =>
    exact ih.trans (dual_step (by omega : 1 ≤ x+257)
      (show transition up (x+257) (weights f x) (weights f (x+1)) from
        fun _ _ hs => weight_step (h _ _ hs) x))

end LateClique.Cubic
