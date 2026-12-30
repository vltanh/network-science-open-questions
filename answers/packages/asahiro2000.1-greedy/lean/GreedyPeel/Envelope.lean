module

public import GreedyPeel.Incidence

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GreedyPeel



/-- The integer edge budget allows the new degree at a nearly regular suffix. See `lem:step`. -/
theorem stepCounts (i a b j : ℕ) (hi : 1 < i) (ha : a < i) (hb : b < i) (hs : a+1 = i → b = 0)
    (hlo : j*(i-1) ≤ a*i+b) (hhi : a*i+b < (j+1)*(i-1)) :
    (j = a ∧ j < i-b) ∨ (j = a+1 ∧ i-b ≤ j ∧ j ≤ i) := by
  have hi' : i-1+1 = i := by omega
  have ha' : a ≤ i-1 := by omega
  have h₁ : a ≤ j := by
    by_contra! hc
    nlinarith [Nat.mul_le_mul_right (i-1) (show j+1 ≤ a by omega),
      Nat.mul_le_mul_left a (Nat.sub_le i 1)]
  have h₂ : j ≤ a+1 := by
    by_contra! hc
    by_cases he : a+1 = i
    · have hb' := hs he
      have hi'' : i-1 = a := by omega
      rw [hi''] at hlo
      nlinarith [Nat.mul_le_mul_right a (show i+1 ≤ j by omega)]
    · have : a+2 ≤ i := by omega
      nlinarith [Nat.mul_le_mul_right (i-1) (show a+2 ≤ j by omega),
        show a*(i-1+1) = a*i by rw [hi']]
  rcases show j = a ∨ j = a+1 by omega with rfl | rfl
  · have hj := congrArg (fun x => j*x) hi'
    change j*(i-1+1) = j*i at hj
    left
    constructor
    · rfl
    · have : j+b < i := by nlinarith
      omega
  · have hj := congrArg (fun x => a*x) hi'
    change a*(i-1+1) = a*i at hj
    right
    have : i ≤ a+1+b := by nlinarith
    omega

private theorem compareFloor {x q r : ℝ} {j d : ℕ}
    (hx : 0 < x) (h : q < ((j : ℝ)+1)*x) (hd : (d : ℝ)*x ≤ r)
    (hr : r ≤ q) : d ≤ j := by
  by_contra! hc
  have hh : (j : ℝ)+1 ≤ d := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hh hx.le]

/-- The maximal recurrence bounds all legal totals and insertion degrees. See `lem:dom`. -/
theorem domination (k : ℝ) (q r : ℕ → ℝ) (j d : ℕ → ℕ) (N : ℕ)
    (hm : maximal k q j N) (hl : legal k r d N) (he : r 0 ≤ q 0) :
    (∀ t ≤ N, r t ≤ q t) ∧ ∀ t < N, d t ≤ j t := by
  have h : ∀ t ≤ N, r t ≤ q t := by
    intro t
    induction t with
    | zero => exact fun _ => he
    | succ t ih =>
      intro ht
      have ht' : t < N := ht
      have hw := hl t ht'
      have hv := hm.2.2.1 t ht'.le
      have hx : 0 < k+t-1 := by linarith [hm.2.1, Nat.cast_nonneg (α := ℝ) t]
      have hu := compareFloor hx hv.2 hw.1 (ih ht'.le)
      have hu' : (d t : ℝ) ≤ j t := by exact_mod_cast hu
      rw [hw.2,hm.2.2.2 t ht']
      linarith [ih ht'.le]
  refine ⟨h, ?_⟩
  intro t ht
  exact compareFloor (by linarith [hm.2.1, Nat.cast_nonneg (α := ℝ) t])
    (hm.2.2.1 t ht.le).2 (hl t ht).1 (h t ht.le)

/-- Initial degrees below two bound every subsequent maximal degree. See `lem:low`. -/
theorem low (k : ℝ) (q : ℕ → ℝ) (j : ℕ → ℕ) (N : ℕ)
    (hm : maximal k q j N) (hj : j 0 ≤ 1) : j N ≤ j 0 := by
  have hv : ∀ t ≤ N, j t ≤ j 0 := by
    intro t
    induction t with
    | zero => exact fun _ => le_rfl
    | succ t ih =>
      intro ht
      have hh : j t ≤ j 0 := ih (by omega)
      have hz : (j t : ℝ) ≤ 1 := by exact_mod_cast hh.trans hj
      apply le_trans _ hh
      have hx : 0 < k+(↑(t+1 : ℕ) : ℝ)-1 := by
        linarith [hm.2.1, Nat.cast_nonneg (α := ℝ) (t+1)]
      apply compareFloor hx _ (hm.2.2.1 _ ht).1 (le_refl _)
      rw [hm.2.2.2 t ht, Nat.cast_add, Nat.cast_one]
      linarith [(hm.2.2.1 t (by omega)).2]
  exact hv N (le_refl _)

private theorem phaseBounds {x q j : ℝ} (hx : 0 < x) (hj : 2 ≤ j)
    (hlo : j*x ≤ q) (hhi : q < (j+1)*x) :
    (j-1)*phase x q j ≤ x ∧ x ≤ j*phase x q j ∧ 0 < phase x q j := by
  have hj' : 0 < j-1 := by linarith
  have hj'' : 0 < j := by linarith
  unfold phase
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · apply div_pos _ (by positivity)
    nlinarith

private theorem cross {x q j : ℝ} (hj : 2 ≤ j) (hhi : q < (j+1)*x)
    (hc : (j+1)*(x+1) ≤ q+2*j) :
    phase x q j ≤ phase (x+1) (q+2*j) (j+1) ∧
    phase (x+1) (q+2*j) (j+1) + 2/(j+1) ≤ phase x q j + 2/j := by
  have hj' : 0 < j-1 := by linarith
  have hj'' : 0 < j := by linarith
  unfold phase
  rw [add_sub_cancel_right]
  constructor <;> field_simp <;> linarith

private theorem phaseStep {x q : ℝ} {j l : ℕ} (hx : 0 < x)
    (hh : (j : ℝ) ≤ x+1) (hj : 2 ≤ j) (hlo : (j : ℝ)*x ≤ q) (hhi : q < ((j : ℝ)+1)*x)
    (hlo' : (l : ℝ)*(x+1) ≤ q+2*j)
    (hhi' : q+2*j < ((l : ℝ)+1)*(x+1)) :
    2 ≤ l ∧ phase x q j ≤ phase (x+1) (q+2*j) l ∧
    phase (x+1) (q+2*j) l + 2/l ≤ phase x q j + 2/j := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h₁ : j ≤ l := compareFloor (by linarith) hhi' (by linarith) (le_refl _)
  have h₂ : l ≤ j+1 := by
    by_contra! hc
    have hc' : (j : ℝ)+2 ≤ l := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ x+1 by linarith)]
  refine ⟨hj.trans h₁, ?_⟩
  rcases show l = j ∨ l = j+1 by omega with rfl | h
  · have : phase (x+1) (q+2*l) l = phase x q l := by
      unfold phase
      congr 1
      ring
    rw [this]
    exact ⟨le_rfl,le_rfl⟩
  · rw [h, Nat.cast_add,Nat.cast_one] at hlo' ⊢
    exact cross hj' hhi hlo'

/-- The cumulative reciprocal growth loss telescopes along all maximal steps. See `thm:env`. -/
theorem envelope (k : ℝ) (q : ℕ → ℝ) (j : ℕ → ℕ) (N : ℕ)
    (hm : maximal k q j N) (hj : 2 ≤ j 0) :
    let a := phase (k-1) (q 0) (j 0)
    let b := phase (k+N-1) (q N) (j N)
    2 ≤ j N ∧ 0 < a ∧ a ≤ b ∧ b + 2/j N ≤ a + 2/j 0 ∧
      ((j N : ℝ)-1)*a ≤ k+N-1 ∧ k+N-1 ≤ (j N : ℝ)*(a + 2/j 0) := by
  let a := phase (k-1) (q 0) (j 0)
  let f := fun t : ℕ => phase (k+t-1) (q t) (j t)
  have hv : ∀ t ≤ N, 2 ≤ j t ∧ a ≤ f t ∧ f t + 2/j t ≤ a + 2/j 0 := by
    intro t
    induction t with
    | zero => simp [f,a,hj]
    | succ t ih =>
      intro ht
      have ht' : t < N := ht
      obtain ⟨h',ha,hb⟩ := ih ht'.le
      obtain ⟨h₁,h₂⟩ := hm.2.2.1 t ht'.le
      have hv := hm.2.2.1 (t+1) ht
      rw [hm.2.2.2 t ht', Nat.cast_add,Nat.cast_one,
        show k+(t+1)-1 = k+t-1+1 by ring] at hv
      have hw := phaseStep (by linarith [hm.2.1, Nat.cast_nonneg (α := ℝ) t])
        (by linarith [hm.1 t ht'.le]) h' h₁ h₂ hv.1 hv.2
      unfold f at *
      rw [hm.2.2.2 t ht', Nat.cast_add,Nat.cast_one,
        show k+(t+1)-1 = k+t-1+1 by ring]
      exact ⟨hw.1,ha.trans hw.2.1,hw.2.2.trans hb⟩
  obtain ⟨hN,hL,hU⟩ := hv N le_rfl
  have hN' : (2 : ℝ) ≤ j N := by exact_mod_cast hN
  have hq := hm.2.2.1 N le_rfl
  have hq' := hm.2.2.1 0 (Nat.zero_le _)
  rw [Nat.cast_zero,add_zero] at hq'
  have ha' : (2 : ℝ) ≤ j 0 := by exact_mod_cast hj
  have ha := (phaseBounds (by linarith [hm.2.1]) ha' hq'.1 hq'.2).2.2
  have hb := phaseBounds (by linarith [hm.2.1, Nat.cast_nonneg (α := ℝ) N])
    hN' hq.1 hq.2
  refine ⟨hN,ha,hL,hU,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hL (by linarith)) hb.1
  · refine hb.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    change f N ≤ a + 2/j 0
    linarith [show (0 : ℝ) ≤ 2/j N by positivity]

end GreedyPeel
