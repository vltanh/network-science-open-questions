module

public import DimerLimit.Vacancies

@[expose] public section

open Finset

namespace DimerLimit

open Real Filter Topology

variable {V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    {G : Edges V} {H : Edges W} {b : Finset V → ℝ} {c : Finset W → ℝ}
    {v : V} {w : W} {a r : ℕ} {B T μ δ ε : ℝ}

/-- The weighted trees of self-avoiding walks agree to depth r. -/
def Agree (b : Finset V → ℝ) (c : Finset W → ℝ) :
    ℕ → Edges V → V → Edges W → W → Prop
  | 0, _, _, _, _ => True
  | r+1, G, v, H, w =>
    ∃ f : V → W, Set.BijOn f ↑(links G v) ↑(links H w) ∧
      ∀ u ∈ links G v, b {u,v} = c {f u,w} ∧
        Agree b c r (snip G v) u (snip H w) (f u)

noncomputable def monoAt (G : Edges V) (b : Finset V → ℝ) (μ : ℝ) (v : V) :=
  vacancy G (activity (tilt b μ)) v

noncomputable def loadMax (a : ℕ) (B T : ℝ) := (2:ℝ)^a * exp (B + T)

noncomputable def decay (D : ℝ) (r : ℕ) := D * (D / (1+D))^r

theorem load_pos (a : ℕ) (B T : ℝ) : 0 < loadMax a B T := by
  unfold loadMax
  positivity

omit [DecidableEq V] [Fintype V] in
theorem monoBounds (G : Edges V) (b : Finset V → ℝ) (μ : ℝ) (v : V) :
    0 ≤ monoAt G b μ v ∧ monoAt G b μ v ≤ 1 :=
  ⟨prob_nonneg (activity_nonneg _ _) _,prob_le_one (activity_nonneg _ _) _⟩

theorem load_bounds (g : Pairs G) (d : Degree G a) (h : Box G b B) (t : μ ≤ T) (v : V) :
    0 ≤ loadAt G (tilt b μ) v ∧ loadAt G (tilt b μ) v ≤ loadMax a B T := by
  unfold loadAt
  constructor
  · exact sum_nonneg fun u _ => mul_nonneg (exp_pos _).le (monoBounds _ _ _ u).1
  calc
    _ ≤ ∑ _ ∈ links G v, exp (B+T) := by
      apply sum_le_sum
      intro u hu
      refine (mul_le_of_le_one_right (exp_pos _).le (monoBounds _ _ _ _).2).trans ?_
      exact exp_le_exp.mpr (add_le_add (le_trans (le_abs_self _) (h _ (mem_links.mp hu))) t)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (link_count g d v) (exp_pos _).le

theorem decay_nonneg {D : ℝ} (h : 0 < D) (r : ℕ) : 0 ≤ decay D r := by
  unfold decay
  positivity

theorem decay_limit {D : ℝ} (h : 0 < D) : Tendsto (decay D) atTop (𝓝 0) := by
  have lt : D/(1+D) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  unfold decay
  simpa only [mul_zero] using!
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt).const_mul D

theorem shrink_load {L L' D p p' : ℝ}
    (hd : 0 < D) (ul : L ≤ D) (ne : 0 ≤ p) (ne' : 0 ≤ p')
    (e : p*(1+L) = 1) (e' : p'*(1+L') = 1)
    (t : L' ≤ (1+decay D r)*L) : p ≤ (1+decay D (r+1))*p' := by
  have step : decay D (r+1) = decay D r * (D/(1+D)) := by
    rw [decay,decay,pow_succ,mul_assoc]
  have aux : L ≤ D/(1+D)*(1+L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h : 1+L' ≤ (1+decay D (r+1))*(1+L) := by
    rw [step]
    linarith [mul_le_mul_of_nonneg_left aux (decay_nonneg hd r)]
  have s := mul_le_mul_of_nonneg_left h (mul_nonneg ne ne')
  linarith [congrArg (fun x => p*x) e',congrArg (fun x => (1+decay D (r+1))*p'*x) e]

theorem monoBase (g : Pairs G) (d : Degree G a) (h : Box G b B) (t : μ ≤ T) (v : V) :
    1 ≤ (1+loadMax a B T) * monoAt G b μ v := by
  rw [mul_comm]
  exact (deletion g (tilt b μ) v).symm.le.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (load_bounds g d h t v).2 _) (monoBounds G b μ v).1)

theorem local_ratio (g : Pairs G) (d : Degree G a) (h : Box G b B)
    (g' : Pairs H) (d' : Degree H a) (h' : Box H c B) (t : μ ≤ T)
    (agr : Agree b c r G v H w) :
    monoAt G b μ v ≤ (1+decay (loadMax a B T) r) * monoAt H c μ w ∧
    monoAt H c μ w ≤ (1+decay (loadMax a B T) r) * monoAt G b μ v := by
  induction r generalizing G H v w with
  | zero =>
    simp only [decay,pow_zero,mul_one]
    exact ⟨(monoBounds G b μ v).2.trans (monoBase g' d' h' t w),
      (monoBounds H c μ w).2.trans (monoBase g d h t v)⟩
  | succ r ih =>
    rw [Agree] at agr
    obtain ⟨f,hf,rel⟩ := agr
    have children (u : V) (hu : u ∈ links G v) :=
      ih (g.subset (snip_sub (v := v))) (d.snip v) (fun e he => h e (snip_sub he))
        (g'.subset (snip_sub (v := w))) (d'.snip w) (fun e he => h' e (snip_sub he))
        (rel u hu).2
    have eq : loadAt H (tilt c μ) w = ∑ u ∈ links G v, exp (tilt c μ {f u,w}) *
        monoAt (snip H w) c μ (f u) :=
      (sum_nbij (g := fun z => exp (tilt c μ {z,w}) * monoAt (snip H w) c μ z) f (fun _ hm => hf.mapsTo hm) hf.injOn hf.surjOn (fun _ _ => rfl)).symm
    have mx := load_pos a B T
    have p := (monoBounds G b μ v).1
    have q := (monoBounds H c μ w).1
    constructor
    · apply shrink_load mx (load_bounds g d h t v).2 p q (deletion g _ _) (deletion g' _ _)
      rw [eq,loadAt,mul_sum]
      apply sum_le_sum
      intro u hu
      rw [mul_left_comm,tilt,tilt,(rel u hu).1]
      exact mul_le_mul_of_nonneg_left (children u hu).2 (exp_pos _).le
    · apply shrink_load mx (load_bounds g' d' h' t w).2 q p (deletion g' _ _) (deletion g _ _)
      rw [eq,loadAt,mul_sum]
      apply sum_le_sum
      intro u hu
      rw [mul_left_comm,tilt,tilt,(rel u hu).1]
      exact mul_le_mul_of_nonneg_left (children u hu).1 (exp_pos _).le

end DimerLimit
