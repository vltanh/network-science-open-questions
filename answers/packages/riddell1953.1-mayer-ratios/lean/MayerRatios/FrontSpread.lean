module

public import MayerRatios.FrontSpreadWalk

@[expose] public section

namespace MayerRatios.Front.Spread

open Filter Topology MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f g : Space d → ℝ} {B : Set (Space d)} {r k : ℝ}

/-- The baseline activity on the region plus an excess with profile g. -/
def extra (B : Set (Space d)) (r k : ℝ) (g : Space d → ℝ) (x : Space d) :=
  B.indicator (fun _ => r) x + k * g x

lemma constant_mild (hb : MeasurableSet B) (hr : 0 ≤ r) :
    mild (B.indicator fun _ => r) :=
  ⟨measurable_const.indicator hb,Set.indicator_nonneg fun _ _ => hr,r,
    Set.indicator_le_self' fun _ _ => hr⟩

private lemma scaled_mild (hg : Gate g) (hk : 0 ≤ k) :
    mild fun x => k * g x :=
  ⟨measurable_const.mul hg.meas,fun x => mul_nonneg hk (hg.nonneg x),k,
    fun x => mul_le_of_le_one_right hk (hg.le_one x)⟩

lemma extra_mild (hb : MeasurableSet B) (hr : 0 ≤ r) (hk : 0 ≤ k) (hg : Gate g) :
    mild (extra B r k g) := by
  obtain ⟨ha,ha',M,hM⟩ := constant_mild hb hr
  obtain ⟨hc,hc',N,hN⟩ := scaled_mild hg hk
  exact ⟨ha.add hc,fun x => add_nonneg (ha' x) (hc' x),M+N,fun x => add_le_add (hM x) (hN x)⟩

private lemma transfer_apply (a : Space d → ℝ) (x : Space d) :
    transfer f a (fun y => k * g y) x = a x * Real.exp (k * step f g x) := by
  unfold transfer step
  simp_rw [mul_left_comm (f (x-_)) k]
  rw [integral_const_mul]

private lemma transfer_mild {a : Space d → ℝ} (hf : Repulsive f) (ha : mild a)
    (hk : 0 ≤ k) (hg : Gate g) :
    mild (transfer f a (fun y => k * g y)) := by
  obtain ⟨hm,ha,M,hM⟩ := ha
  rw [show transfer f a (fun y => k * g y) = fun x => a x * Real.exp (k * step f g x)
    from funext (transfer_apply a)]
  refine ⟨hm.mul (measurable_const.mul (step_meas hf hg.meas)).exp,
    fun x => mul_nonneg (ha x) (Real.exp_pos _).le,M*Real.exp (k*mass f),?_⟩
  intro x
  exact mul_le_mul (hM x) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (step_bound hf hg x) hk)) (Real.exp_pos _).le ((ha x).trans (hM x))

/-- Fraction of the excess retained on each step of the stopped walk. -/
def fraction (f : Space d → ℝ) := min (1/2) (radius f * mass f / 4)

lemma positive (hf : Repulsive f) : 0 < radius f := by
  have hm : 0 < mass f := hf.pos
  have hgr : 0 < growth f := Real.exp_pos _
  unfold radius
  positivity

lemma fraction_pos (hf : Repulsive f) : 0 < fraction f := by
  have hm : 0 < mass f := hf.pos
  have hr := positive hf
  unfold fraction
  positivity

private lemma step_gain (hf : Repulsive f) (hb : MeasurableSet B)
    (hr : radius f / 2 ≤ r) (hk : 0 ≤ k) (n : ℕ) :
    extra B r (k*fraction f) (walk f B (n+1)) ≤
      transfer f (extra B r (k/2) (walk f B n)) (fun y => k/2 * walk f B n y) := by
  have hg := walk_gate hf hb n
  have hk' : 0 ≤ k/2 := by positivity
  have hr₀ := (half_pos (positive hf)).le.trans hr
  have hm : 0 < mass f := hf.pos
  intro x
  rw [transfer_apply]
  unfold extra
  have hw := step_nonneg hf hg x
  have he := Real.add_one_le_exp (k/2 * step f (walk f B n) x)
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx,walk,hx,↓reduceIte]
    let w := step f (walk f B n) x
    have hgain : fraction f * (w / mass f) ≤ r/2 * w := by
      calc
        _ ≤ radius f * mass f / 4 * (w / mass f) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hw hm.le)
        _ = radius f / 4 * w := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hw
    calc
      _ ≤ r + k * (r/2 * w) := by
        rw [mul_assoc k]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hgain hk) _
      _ = r * (k/2*w + 1) := by ring
      _ ≤ r * Real.exp (k/2*w) := mul_le_mul_of_nonneg_left he hr₀
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hk' (hg.nonneg _))) (Real.exp_pos _).le
  rw [Set.indicator_of_notMem hx,outside _ hx,outside _ hx,zero_add,zero_add,mul_one,mul_one]
  calc
    _ ≤ k * (1/2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hk
    _ = k/2 * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (mul_nonneg hk' hw)).trans he) hk'

/-- Each transfer preserves control of a multiple of the stopped walk above the baseline. -/
lemma iteration (hf : Repulsive f) (hb : MeasurableSet B) (hr : radius f / 2 ≤ r)
    (hm : ∀ {a b : Space d → ℝ} {M : ℝ}, mild a → mild b → a ≤ b →
      controlled f b M → controlled f a M)
    (hu : ∀ {a b : Space d → ℝ} {M : ℝ}, mild a → mild b →
      controlled f (a+b) M → controlled f (transfer f a b) M)
    {M : ℝ} (hc : controlled f (fun _ => r) M) (n : ℕ) :
    controlled f (extra B r (r*fraction f^n) (walk f B n)) M := by
  have hr₀ := (half_pos (positive hf)).le.trans hr
  have hγ := fraction_pos hf
  induction n with
  | zero =>
    rwa [show extra B r (r*fraction f^0) (walk f B 0) = fun _ => r by
      funext x
      by_cases hx : x ∈ B <;> simp [walk,extra,hx]]
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    let k := r*fraction f^n
    let g := walk f B n
    have hg := walk_gate hf hb n
    have hk : 0 ≤ k := by unfold k; positivity
    have hk' : 0 ≤ k/2 := by positivity
    have ha := extra_mild hb hr₀ hk' hg
    refine hm (extra_mild hb hr₀ (mul_nonneg hk hγ.le) (walk_gate hf hb (n+1)))
      (transfer_mild hf ha hk' hg) (step_gain hf hb hr hk n)
      (hu ha (scaled_mild hg hk') ?_)
    rw [show extra B r (k/2) g + (fun y => k/2 * g y) = extra B r k g by
      funext x
      simp only [Pi.add_apply,extra]
      ring]
    exact ih

end
end MayerRatios.Front.Spread

namespace MayerRatios.Front

open MeasureTheory Spread

/-- Missing volume at a fixed scale makes room above the bulk threshold. -/
theorem spare {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    (hg : ∀ r : ℝ, 0 < r → r < radius f → ∃ M : ℝ, 0 < M ∧ controlled f (fun _ => r) M)
    (hm : ∀ {a b : Space d → ℝ} {M : ℝ}, mild a → mild b → a ≤ b →
      controlled f b M → controlled f a M)
    (hu : ∀ {a b : Space d → ℝ} {M : ℝ}, mild a → mild b →
      controlled f (a+b) M → controlled f (transfer f a b) M)
    {L h : ℝ} (hL : 0 < L) (hh : 0 < h) :
    ∃ s M : ℝ, radius f < s ∧ 0 < M ∧ ∀ B : Set (Space d), MeasurableSet B →
      (∀ x ∈ B, h ≤ volume.real (Metric.closedBall x L \ B)) →
      controlled f (B.indicator fun _ => s) M := by
  obtain ⟨m,δ,hδ,hhit⟩ := holes hf hL hh
  let C := 1 + fraction f^m * δ
  have hγ := fraction_pos hf
  have hC : 1 < C := lt_add_of_pos_right _ (by positivity)
  have hC₀ := zero_lt_one.trans hC
  have hR := positive hf
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (max_lt (half_lt_self hR) (div_lt_self hR hC))
  obtain ⟨hr,hr'⟩ := max_lt_iff.mp hr₁
  have hr₀ := (half_pos hR).trans hr
  obtain ⟨M,hM,hc⟩ := hg r hr₀ hr₂
  refine ⟨r*C,M,(div_lt_iff₀ hC₀).mp hr',hM,?_⟩
  intro B hb hholes
  have hk : 0 ≤ r * fraction f^m := by positivity
  have he := extra_mild hb hr₀.le hk (walk_gate hf hb m)
  refine hm (constant_mild hb (mul_pos hr₀ hC₀).le) he ?_ (iteration hf hb hr.le hm hu hc m)
  intro x
  by_cases hx : x ∈ B
  · unfold extra
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
    calc
      _ = r + r * fraction f^m * δ := by unfold C; ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (hhit B hb x (hholes x hx)) hk) _
  rw [Set.indicator_of_notMem hx]
  exact he.2.1 x

end MayerRatios.Front
