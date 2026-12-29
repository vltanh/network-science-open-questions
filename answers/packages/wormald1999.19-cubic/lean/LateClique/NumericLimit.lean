module

public import LateClique.NumericScale

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace LateClique.Cubic

lemma rising_upper {j : ℕ} (hj : 4 ≤ j) :
    rising 0 j 4 ≤ (3*(j:ℝ))^4 := by
  have h (i : ℕ) (hi : i ∈ range 4) :
      (2:ℕ)*(j:ℝ)+(0:ℕ)+i+1 ≤ 3*(j:ℝ) := by
    have he : (i:ℝ)+1 ≤ j := by exact_mod_cast ((mem_range.mp hi).trans_le hj)
    push_cast
    linarith
  simpa only [rising,prod_const,card_range] using
    prod_le_prod₀ (fun _ _ => by positivity) h

lemma rising_lower (j r : ℕ) : (j:ℝ)^r ≤ rising 4 j r := by
  have h (i : ℕ) (_ : i ∈ range r) : (j:ℝ) ≤ (2:ℕ)*(j:ℝ)+(4:ℕ)+i+1 := by
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  simpa only [rising,prod_const,card_range] using
    prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) h

/-- A weight of degree at most 4 + e on a proper subset of size e
makes a negligible contribution, by the general charge estimate. -/
lemma weight_estimate (x e : ℕ) (he : e ≤ 5) (p : Poly) (hp : p.length ≤ 4+e+1) :
    let j := x+256
    rising 0 j 4 * (val x p * scale x) * j ≤
      (81 * val 1 p * window 0) * rising 4 j (layer 3 e) := by
  let j := x+256
  let r := layer 3 e
  have hj : 4 ≤ j := by omega
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have he' : 9+e ≤ 10+r := by
    have := layer_min (by decide : 1 ≤ 3) e
    omega
  have h₁ : val x p ≤ val 1 p * (j:ℝ)^(4+e) := by
    simpa only [j,Nat.cast_add,Nat.cast_ofNat] using val_growth p x (4+e) hp
  have h₂ : scale x * (j:ℝ)^10 ≤ window 0 := by
    simpa only [j,Nat.cast_add,Nat.cast_ofNat] using scale_growth x
  have hs := scale_pos x
  have hn := val_nonneg (Nat.cast_nonneg x) p
  have hn' := val_nonneg zero_le_one p
  calc
    _ ≤ (3*(j:ℝ))^4 * (val 1 p * (j:ℝ)^(4+e) * scale x) * j :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (rising_upper hj) (mul_le_mul_of_nonneg_right h₁ hs.le)
          (mul_nonneg hn hs.le) (by positivity)) (Nat.cast_nonneg _)
    _ = 81 * val 1 p * scale x * (j:ℝ)^(9+e) := by rw [pow_add,pow_add]; ring
    _ ≤ 81 * val 1 p * scale x * (j:ℝ)^(10+r) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj' he') (by positivity)
    _ = 81 * val 1 p * (scale x * (j:ℝ)^10) * (j:ℝ)^r := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (rising_lower j r) (by positivity) (by have := window_pos 0; positivity)

def short (f : Row Poly) : Prop :=
  ∀ e a, Shape e a → (f.get e a).length ≤ 4+e+1

def term (f : Row Poly) (U : EdgeSet 4) (x : ℕ) :=
  rising 0 (x+256) 4 * ((weights f x).weight U * tailProb E U (x+256))

lemma proper_vanish {f : Row Poly} (h : short f) (U : EdgeSet 4)
    (hu : U ∈ E.powerset.erase E) : Tendsto (term f U) atTop (𝓝 0) := by
  obtain ⟨hne,hU⟩ := mem_erase.mp hu
  have hs := mem_powerset.mp hU
  have he : #U ≤ 5 := by
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩)
    rw [card_E] at this
    omega
  let p := f.weight U
  let c := 81 * val 1 p * window 0
  have ha := (charge_small (by decide : 3 ≤ 3) target hs).comp (tendsto_add_atTop_nat 256)
  have ht := ha.const_mul c
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro x
    rw [term,Row.weight,weights,Row.get_map]
    exact mul_nonneg (rising_pos _ _ _).le (mul_nonneg
      (mul_nonneg (val_nonneg (Nat.cast_nonneg _) _) (scale_pos _).le) (tail_pos target hs _).le)
  intro x
  let j := x+256
  change term f U x ≤ c * (charge 3 E U j / j)
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < j))]
  have hw := weight_estimate x #U he p (h _ _ (shape hs))
  rw [term,Row.weight,weights,Row.get_map,charge]
  convert mul_le_mul_of_nonneg_right hw (tail_pos target hs j).le using 1 <;>
    dsimp only [j,p,c,Row.weight] <;> ring

lemma value_limit {L : ℝ}
    (hL : Tendsto (fun j : ℕ => (j:ℝ)^4 * tailProb E E j) atTop (𝓝 L))
    {f : Row Poly} (h : short f) (hf : ∀ up, test up 6 4 f.full [] = true) :
    Tendsto (fun x : ℕ => value (x+256) (weights f x)) atTop
      (𝓝 (((start f).full:ℝ) * (2^4 * L))) := by
  have ht : Tendsto (scaled E) atTop (𝓝 (2^4 * L)) := by
    apply ((rising_limit 4).mul hL).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    unfold scaled
    field_simp
  have hq := small_sum (E.powerset.erase E) (f:=term f) (proper_vanish h)
  have hr := hq.add ((ht.comp (tendsto_add_atTop_nat 256)).const_mul ((start f).full:ℝ))
  rw [zero_add] at hr
  refine hr.congr' (.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [value,mul_sum,← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl E))]
  congr 1
  rw [Row.weight,card_E,target.all_active (by decide),card_univ,Fintype.card_fin,scaled]
  change _ * _ = _ * ((weights f x).full * _)
  rw [full_weight hf]
  ring

lemma certificate_bound {L : ℝ}
    (hL : Tendsto (fun j : ℕ => (j:ℝ)^4 * tailProb E E j) atTop (𝓝 L))
    {f : Row Poly} (h : short f) (hf : ∀ up, test up 6 4 f.full [] = true)
    {up : Bool} (ht : comparison up f) :
    bound up (24 * tally (back up 256 (start f))) ((start f).full * (2^4 * L)) := by
  have hl := value_limit hL h hf
  cases up
  · exact ge_of_tendsto hl (.of_forall (comparison_bound ht))
  · exact le_of_tendsto hl (.of_forall (comparison_bound ht))

end LateClique.Cubic
