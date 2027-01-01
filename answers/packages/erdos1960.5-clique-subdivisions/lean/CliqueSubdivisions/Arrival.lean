module

public import CliqueSubdivisions.Orthants

/-! The marginal count law and compact positive windows. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

theorem prob_congr {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {E F : Ω → Prop}
    (h : ∀ x, E x ↔ F x) : prob w E = prob w F := by
  rw [show E = F from funext fun x => propext (h x)]

theorem tail_continuous (D b : ℕ) : Continuous (fun t => tail (intensity D t) b) := by
  unfold tail intensity
  fun_prop

theorem tail_zero {D b : ℕ} (hD : 4 ≤ D) (hb : 0 < b) {t : ℝ} (ht : t ≤ 0) :
    tail (intensity D t) b = 0 := by
  have hr : intensity D t = 0 := by simp [intensity,max_eq_right ht,zero_pow (show D ≠ 0 by omega)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simp [tail,hr,sum_range_succ']

theorem tail_atTop {D : ℕ} (hD : 4 ≤ D) (b : ℕ) :
    Tendsto (fun t => tail (intensity D t) b) atTop (𝓝 1) := by
  have hmax : Tendsto (fun t : ℝ => max t 0) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id
  have h : Tendsto (intensity D) atTop atTop :=
    ((tendsto_pow_atTop (show D ≠ 0 by omega)).comp
      (hmax.const_mul_atTop (by norm_num : (0:ℝ) < 2))).atTop_div_const (by positivity)
  have hi (i : ℕ) : Tendsto
      (fun t => Real.exp (-intensity D t) * intensity D t ^ i / i.factorial) atTop (𝓝 0) := by
    have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp h).div_const
      (i.factorial : ℝ)
    rw [zero_div] at he
    simpa only [Function.comp_apply,mul_comm] using he
  simpa [tail] using (tendsto_finsetSum (range b) (fun i _ => hi i)).const_sub 1

private theorem one_time {D : ℕ} {B : ∀ n, ℝ → EdgeSet n → Prop} (hm : CoreMoments D B)
    (b : ℕ) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n => prob (independent (edgeProb n D u)) (hubs (n := n) D b))
      atTop (𝓝 (tail (intensity D u) b)) := by
  let w (n : ℕ) (S : EdgeSet n) := independent (edgeProb n D u) S
  have ht := restricted_tail w (fun n => B n u) (fun _ S => supply (host S) D)
    (intensity D u) (fun n => edge_nonneg n D u) (hm u hu) b
  have hg : Tendsto (fun n => prob (w n) (B n u)) atTop (𝓝 1) := by
    simpa [moment,prob,w] using hm u hu 0
  have h := ht.add (hg.const_sub 1)
  rw [sub_self,add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht h
  · exact fun n => prob_mono (edge_nonneg n D u) (fun _ hx => hx.2)
  · intro n
    have h1 : ∑ S, w n S = 1 := independent_sum _ _
    have hh := prob_add (w := w n) (A := hubs D b)
      (B := fun S => B n u S ∧ hubs D b S) (C := fun S => ¬ B n u S)
      (edge_nonneg n D u) (fun _ hx hy hc => hy ⟨hc,hx⟩)
    rw [prob_not h1] at hh
    exact hh

private theorem forall_unit (P : Unit → Prop) : (∀ i, P i) ↔ P () :=
  ⟨fun h => h (),fun h => fun | () => h⟩

private theorem singleton_law {D : ℕ} {B : ∀ n, ℝ → EdgeSet n → Prop} (hm : CoreMoments D B)
    (b : ℕ) : PositiveLaw (fun _ : Unit => D) (fun _ => b)
      (fun x => tail (intensity D (x ())) b) := by
  intro u hu
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  let w (n : ℕ) (S : EdgeSet n) := independent (edgeProb n D (u ())) S
  let wt (n : ℕ) (x : Unit → EdgeSet n) := w n (x ())
  refine ⟨wt,fun n => ?_,?_⟩
  · have hw : ∑ x, wt n x = 1 := by
      rw [← independent_sum (n.choose 2) (edgeProb n D (u ()))]
      exact Fintype.sum_equiv (Equiv.funUnique Unit (EdgeSet n)) _ _ (fun _ => rfl)
    refine ⟨fun _ => edge_nonneg n D (u ()) _,hw,?_,?_,?_⟩
    · intro x _
      obtain ⟨π,hπ⟩ := reveal_order (x ())
      exact ⟨π,fun | () => hπ⟩
    · intro π x
      simp [wt,w,independent,card_image_of_injective _ π.injective]
    · rintro ⟨⟩ f
      exact Fintype.sum_equiv (Equiv.funUnique Unit (EdgeSet n)) _ _ (fun _ => rfl)
  · apply (one_time hm b (u ()) (hu ())).congr
    intro n
    symm
    apply Fintype.sum_equiv (Equiv.funUnique Unit (EdgeSet n))
    intro x
    simp only [forall_unit]
    rfl

theorem count_limit (D b : ℕ) (hD : 4 ≤ D) (hb : 0 < b)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (t : ℕ → ℝ) (x : ℝ) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      byTime D (hubs D b) π (t n))) atTop (𝓝 (tail (intensity D x) b)) := by
  have h := joint_count_limit (fun _ : Unit => D) (fun _ => b) (fun _ => hD)
    (fun y => tail (intensity D (y ())) b)
    ((tail_continuous D b).comp (continuous_apply ())) (by
      rintro y ⟨⟨⟩,hy⟩
      exact tail_zero hD hb hy)
    (singleton_law hm b) (fun n _ => t n) (fun _ => x) (fun _ => ht)
  simpa only [forall_unit] using h

theorem earlier (D : ℕ) {P : EdgeSet n → Prop} {π : Ordering n} {t u : ℝ}
    (ht : t ≤ u) (h : byTime D P π t) : byTime D P π u := by
  obtain ⟨m,hm,hc⟩ := h
  exact ⟨m,hm,hc.trans ht⟩

theorem first_unique {P : EdgeSet n → Prop} {π : Ordering n} {i j : ℕ}
    (hi : arrives P π i) (hj : arrives P π j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hj.2 _ h hi.1).elim
  · exact h
  · exact (hi.2 _ h hj.1).elim

private theorem in_window {a c : ℝ} (ha : 0 < a) {D : ℕ} {P : EdgeSet n → Prop}
    {π : Ordering n} (hc : byTime D P π c) (hn : ¬ byTime D P π a) :
    ∃ m ∈ steps n D a c, arrives P π (m.val+1) := by
  obtain ⟨i,hi,ht⟩ := hc
  have hl : a < rescaled n D i := lt_of_not_ge fun h => hn ⟨i,hi,h⟩
  have hp : 0 < i := by
    by_contra! h
    have he : i = 0 := by omega
    have hw : 0 ≤ width n D := Real.rpow_nonneg (by positivity) _
    have hf : rescaled n D 0 ≤ 0 := by
      rw [rescaled,mul_zero,zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (by simp) hw
    rw [he,Nat.cast_zero] at hl
    exact (ha.trans hl).not_ge hf
  have hu : i ≤ n.choose 2 := by
    by_contra! h
    apply hi.2 _ h
    rw [reveal_full _ _ le_rfl,← reveal_full π i h.le]
    exact hi.1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨⟨m,by omega⟩,mem_filter.mpr ⟨mem_univ _,hl,ht⟩,hi⟩

/-- The count first crosses in a compact positive interval with arbitrarily
high probability. Bounds at its endpoints suffice. -/
theorem compact_capture {D b : ℕ} (hD : 4 ≤ D) (hb : 0 < b)
    {B : ∀ n, ℝ → EdgeSet n → Prop} (hm : CoreMoments D B) {ε : ℝ} (hε : 0 < ε) :
    ∃ a c : ℝ, 0 < a ∧ a < c ∧ ∀ᶠ n in atTop,
      1 - ε ≤ prob uniformOrder (fun π : Ordering n =>
        ∃ m ∈ steps n D a c, arrives (hubs D b) π (m.val+1)) := by
  have hl := ((tail_continuous D b).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨a,ha,hfa⟩ := (h0.and (hl.eventually_lt_const
    (show tail (intensity D 0) b < ε / 2 by rw [tail_zero hD hb le_rfl]; positivity))).exists
  obtain ⟨c,hc,hfc⟩ := ((eventually_gt_atTop a).and ((tail_atTop hD b).eventually_const_lt
    (show 1 - ε / 2 < 1 by linarith))).exists
  have hh (t : ℝ) := count_limit D b hD hb B hm (fun _ => t) t tendsto_const_nhds
  have hlower := ((hh c).sub (hh a)).eventually_const_lt
    (show 1 - ε < tail (intensity D c) b - tail (intensity D a) b by linarith)
  refine ⟨a,c,ha,hc,?_⟩
  filter_upwards [hlower] with n hn
  refine hn.le.trans (sub_le_iff_le_add.mpr ?_)
  apply prob_add uniform_nonneg
  intro π hπ hf
  exact by_contra fun h => hf (in_window ha hπ h)

end

end CliqueSubdivisions
