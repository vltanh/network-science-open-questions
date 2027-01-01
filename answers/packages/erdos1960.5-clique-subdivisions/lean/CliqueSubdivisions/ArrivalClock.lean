module

public import CliqueSubdivisions.PivotLower

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Forest

/-- Last integer step whose rescaled time does not exceed t, clipped at zero. -/
def clockStep (n D : ℕ) (t : ℝ) := ⌊((n:ℝ) + t * width n D) / 2⌋₊

private lemma forall_one (P : Unit → Prop) : (∀ i, P i) ↔ P () :=
  ⟨fun h => h (),fun h => fun | () => h⟩

private lemma positive_unit (D b : ℕ) (hD : 4 ≤ D) :
    PositiveLaw (fun _ : Unit => D) (fun _ => b)
      (fun x => tail (intensity D (x ())) b) := by
  intro u hu
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  let w (n : ℕ) (x : Unit → EdgeSet n) := independent (edgeProb n D (u ())) (x ())
  refine ⟨w,fun n => ?_,?_⟩
  · have hw : ∑ x, w n x = 1 := by
      rw [← independent_sum (n.choose 2) (edgeProb n D (u ()))]
      exact Fintype.sum_equiv (Equiv.funUnique Unit (EdgeSet n)) _ _ (fun _ => rfl)
    refine ⟨fun _ => edge_nonneg n D (u ()) _,hw,?_,?_,?_⟩
    · intro x _
      obtain ⟨π,hπ⟩ := reveal_order (x ())
      exact ⟨π,fun | () => hπ⟩
    · intro π x
      simp [w,independent,card_image_of_injective _ π.injective]
    · rintro ⟨⟩ f
      exact Fintype.sum_equiv (Equiv.funUnique Unit (EdgeSet n)) _ _ (fun _ => rfl)
  apply (Pivot.count_positive hD b (hu ())).congr
  intro n
  symm
  apply Fintype.sum_equiv (Equiv.funUnique Unit (EdgeSet n))
  intro x
  simp only [forall_one]
  rfl

theorem time_tail (D b : ℕ) (hD : 4 ≤ D) (hb : 0 < b)
    (t : ℕ → ℝ) (x : ℝ) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      byTime D (hubs D b) π (t n))) atTop (𝓝 (tail (intensity D x) b)) := by
  have h := joint_count_limit (fun _ : Unit => D) (fun _ => b) (fun _ => hD)
    (fun y => tail (intensity D (y ())) b)
    ((tail_continuous D b).comp (continuous_apply ())) (by
      rintro y ⟨⟨⟩,hy⟩
      exact tail_zero hD hb hy)
    (positive_unit D b hD) (fun n _ => t n) (fun _ => x) (fun _ => ht)
  simpa only [forall_one] using h

theorem step_tail (D b : ℕ) (hD : 4 ≤ D) (hb : 0 < b)
    (M : ℕ → ℕ) (x : ℝ) (ht : Tendsto (fun n => rescaled n D (M n)) atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      hubs D b (reveal π (M n)))) atTop (𝓝 (tail (intensity D x) b)) := by
  apply (time_tail D b hD hb _ x ht).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact prob_congr fun π =>
    ⟨step_of_byTime hn (hubs_mono D b) le_rfl,byTime_of_step hn le_rfl⟩

private lemma clock_pos {D : ℕ} (hD : 4 ≤ D) {t : ℕ → ℝ} {x : ℝ}
    (ht : Tendsto t atTop (𝓝 x)) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ ((n:ℝ)+t n * width n D)/2 := by
  have h := ht.div_atTop (factor_grows hD)
  filter_upwards [eventually_gt_atTop 0,
    h.eventually_const_le (by norm_num : (-1:ℝ) < 0)] with n hn he
  have hp : (0:ℝ) < n := by positivity
  rw [width,Real.rpow_sub hp,Real.rpow_one]
  unfold factorD at he
  rw [← mul_div_assoc,mul_comm (t n),mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

private lemma clock_bounds {n D : ℕ} {t : ℝ} (hn : 0 < n)
    (hp : 0 ≤ ((n:ℝ)+t * width n D)/2) :
    t - 2/width n D ≤ rescaled n D (clockStep n D t) ∧
      rescaled n D (clockStep n D t) ≤ t := by
  have hw := width_pos hn D
  unfold rescaled clockStep
  constructor
  · rw [le_div_iff₀ hw,sub_mul,div_mul_cancel₀ _ hw.ne']
    linarith only [Nat.lt_floor_add_one (((n:ℝ)+t*width n D)/2)]
  rw [div_le_iff₀ hw]
  linarith only [Nat.floor_le hp]

theorem clock_limit (D : ℕ) (hD : 4 ≤ D) (t : ℕ → ℝ) (x : ℝ)
    (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun n => rescaled n D (clockStep n D (t n))) atTop (𝓝 x) := by
  have hd : 0 < 1-1/(D:ℝ) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_one
      (show (1:ℝ) < D by exact_mod_cast (show 1 < D by omega)) |>.trans_eq (div_one 1))
  have hw : Tendsto (fun n => width n D) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  have hl := ht.sub (hw.const_div_atTop 2)
  rw [sub_zero] at hl
  have hh := ((eventually_gt_atTop 0).and (clock_pos hD ht)).mono
    (fun _ h => clock_bounds h.1 h.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

theorem clock_iff (D : ℕ) (hD : 4 ≤ D) (t : ℕ → ℝ) (x : ℝ)
    (ht : Tendsto t atTop (𝓝 x)) :
    ∀ᶠ n in atTop, ∀ (π : Ordering n) (P : EdgeSet n → Prop),
      Monotone P → (byTime D P π (t n) ↔ P (reveal π (clockStep n D (t n)))) := by
  filter_upwards [eventually_gt_atTop 0,clock_pos hD ht] with n hn hpos
  intro π P hm
  refine ⟨?_,byTime_of_step hn (clock_bounds hn hpos).2⟩
  rintro ⟨m,he,ht'⟩
  have hw := width_pos hn D
  rw [rescaled,div_le_iff₀ hw] at ht'
  exact hm (reveal_mono π (Nat.le_floor (by linarith only [ht']))) he.1

end

end CliqueSubdivisions.Arrival
