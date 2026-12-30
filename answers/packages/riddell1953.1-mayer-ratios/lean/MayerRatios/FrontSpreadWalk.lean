module

public import MayerRatios.FrontSpreadCube

@[expose] public section

namespace MayerRatios.Front.Spread

open Filter Topology MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f g : Space d → ℝ} {B : Set (Space d)} {r k : ℝ}

/-- The walk is stopped as soon as it enters the complement of the region. -/
def walk (f : Space d → ℝ) (B : Set (Space d)) : ℕ → Space d → ℝ
  | 0 => Bᶜ.indicator (fun _ => (1:ℝ))
  | n+1 => fun x => if x ∈ B then step f (walk f B n) x / mass f else 1

lemma walk_gate (hf : Repulsive f) (hb : MeasurableSet B) (n : ℕ) :
    Gate (walk f B n) := by
  have hm : 0 < mass f := hf.pos
  induction n with
  | zero =>
    rw [walk]
    exact ⟨measurable_const.indicator hb.compl,Set.indicator_nonneg fun _ _ => zero_le_one,
      Set.indicator_le_self' fun _ _ => zero_le_one⟩
  | succ n ih =>
    rw [walk]
    refine ⟨Measurable.ite hb ((step_meas hf ih.meas).div_const _) measurable_const,?_,?_⟩
    · intro x
      split
      · exact div_nonneg (step_nonneg hf ih x) hm.le
      exact zero_le_one
    intro x
    split
    · exact (div_le_one hm).mpr (step_bound hf ih x)
    exact le_rfl

lemma outside (f : Space d → ℝ) {x : Space d} (hx : x ∉ B) (n : ℕ) :
    walk f B n x = 1 := by
  cases n <;> simp [walk,hx]

private lemma one_step (hf : Repulsive f) (hb : MeasurableSet B) (n : ℕ) (x : Space d) :
    step f (walk f B n) x ≤ mass f * walk f B (n+1) x := by
  have hm : 0 < mass f := hf.pos
  by_cases hx : x ∈ B
  · simp [walk,hx,mul_div_cancel₀ _ hm.ne']
  rw [outside _ hx,mul_one]
  exact step_bound hf (walk_gate hf hb n) x

private lemma two_steps (hf : Repulsive f) (hb : MeasurableSet B) (n : ℕ) (x : Space d) :
    step f (step f (walk f B n)) x ≤ mass f^2 * walk f B (n+2) x := by
  have hn := walk_gate hf hb n
  have hn' := walk_gate hf hb (n+1)
  have hm : 0 < mass f := hf.pos
  calc
    _ ≤ ∫ y, mass f * (f (x-y) * walk f B (n+1) y) := by
      refine integral_mono (step_twice_int hf hn x) ((step_int hf hn' x).const_mul _) ?_
      intro y
      dsimp only
      rw [mul_left_comm (mass f)]
      exact mul_le_mul_of_nonneg_left (one_step hf hb n y) (hf.nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_step hf hb (n+1) x) hm.le

def reaches (f : Space d → ℝ) (r : ℝ) :=
  ∃ m : ℕ, ∃ k : ℝ, 0 < k ∧ ∀ B : Set (Space d), MeasurableSet B →
    ∀ n : ℕ, ∀ x : Space d, k * (∫ y in closedBall x r, walk f B n y) ≤ walk f B (n+m) x

private lemma short (hf : Repulsive f) {L : ℝ} (hL : 0 < L) : ∃ r : ℝ, 0 < r ∧ reaches f r := by
  obtain ⟨c,ε,hc,hε,ho⟩ := Away.overlap_near hf
  have hm : 0 < mass f := hf.pos
  refine ⟨min L (ε/2),lt_min hL (half_pos hε),2,c * mass f / mass f^2,by positivity,?_⟩
  intro B hb n x
  have hcor (b : Space d) (h : ‖b‖ ≤ min L (ε/2)) : c * mass f ≤ ∫ u, f u * f (u+b) :=
    (le_div_iff₀ hm).mp (ho b (h.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (mass f^2)]
  exact (twice hf (walk_gate hf hb n) x hcor).trans (two_steps hf hb n x)

private lemma grow (hf : Repulsive f) (hr : 0 < r) (he : reaches f r) :
    reaches f (3/2*r) := by
  let v := volume.real (closedBall (0:Space d) (r/4))
  have hv : 0 < v := cube_mass _ (by positivity)
  obtain ⟨m,k,hk,h⟩ := he
  refine ⟨m+m,k*k*v,by positivity,?_⟩
  intro B hb n x
  have hg := walk_gate hf hb n
  have h₁ := cube_twice hr hg x
  have h₂ := integral_mono ((cube_integral_int hr hg x).const_mul k)
    (gate_int (walk_gate hf hb (n+m)) x r) (h B hb n)
  rw [integral_const_mul] at h₂
  rw [mul_assoc (k*k),mul_assoc k k,← Nat.add_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h₁ hk.le).trans h₂) hk.le).trans (h B hb (n+m) x)

private lemma full (hf : Repulsive f) {L : ℝ} (hL : 0 < L) : reaches f L := by
  obtain ⟨r,hr,h⟩ := short hf hL
  have hi (n : ℕ) : reaches f ((3/2)^n * r) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact grow hf (by positivity) ih
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 3/2)).eventually (eventually_ge_atTop (L/r))).exists
  have hl := (div_le_iff₀ hr).mp hn
  obtain ⟨m,k,hk,hk'⟩ := hi n
  refine ⟨m,k,hk,?_⟩
  intro B hb n' x
  have hg := walk_gate hf hb n'
  exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set (gate_int hg x _)
    (.of_forall hg.nonneg) (.of_forall (closedBall_subset_closedBall hl))) hk.le).trans
    (hk' B hb n' x)

/-- A fixed lower bound on the missing volume yields a common hitting probability. -/
lemma holes (hf : Repulsive f) {L h : ℝ} (hL : 0 < L) (hh : 0 < h) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set (Space d), MeasurableSet B →
      ∀ x : Space d, h ≤ volume.real (closedBall x L \ B) → δ ≤ walk f B m x := by
  obtain ⟨m,k,hk,hk'⟩ := full hf hL
  refine ⟨m,k*h,mul_pos hk hh,?_⟩
  intro B hb x hx
  have he : (∫ y in closedBall x L, walk f B 0 y) = volume.real (closedBall x L \ B) := by
    rw [walk,setIntegral_indicator hb.compl,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have hi := hk' B hb 0 x
  rw [zero_add,he] at hi
  exact (mul_le_mul_of_nonneg_left hx hk.le).trans hi

end
end MayerRatios.Front.Spread
