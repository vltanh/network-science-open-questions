module

public import RangeTail.Forecast

@[expose] public section
open Finset
open Real (exp exp_pos exp_add)
open scoped Classical
noncomputable section

namespace RangeTail

namespace Forecast

variable {V Ω : Type} [Fintype V] (s : Forecast V Ω)

/-- Coefficient of a retained prediction error for a fixed budget. -/
def coefficient (k : V → ℕ) (a w b : V → ℝ) (i : ℕ) (ω : Ω) (v : V) : ℝ :=
  w v * (factor (2*s.u) (k v) (b v) (s.p ω v) (s.y ω v) i - cdf (k v) (a v))

/-- Forward score increment. -/
def forward (k : V → ℕ) (a w b : V → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∑ v, s.coefficient k a w b i ω v * ((s.y ω v i : ℝ) - s.p ω v i)

variable {k : V → ℕ} {a w : V → ℝ}

lemma coefficient_bound (k : V → ℕ) (ha : ∀ v, 0 ≤ a v) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (b : V → ℝ) (i : ℕ) (ω : Ω) (v : V) : |s.coefficient k a w b i ω v| ≤ 1 := by
  unfold coefficient
  rw [abs_mul,abs_of_nonneg (hw v).1]
  have ht := factor_bounds (2*s.u) (k v) (b v) (s.p ω v) (s.y ω v) i
  apply le_trans _ (hw v).2
  exact mul_le_of_le_one_right (hw v).1 (by
    rw [abs_le]
    constructor <;> linarith [cdf_nonneg (k v) (ha v), cdf_le_one (k v) (ha v)])

lemma coefficient_known (k : V → ℕ) (a w b : V → ℝ) (i j : ℕ)
    (hj : i+1-2*s.u ≤ j) (hk : ∀ t ≤ i, ∀ v, Known s.X j (fun ω => s.p ω v t))
    (v : V) : Known s.X j (fun ω => s.coefficient k a w b i ω v) := by
  intro ω η he
  have hy : residual (k v) (s.y ω v) (i-2*s.u) = residual (k v) (s.y η v) (i-2*s.u) := by
    unfold residual
    congr 1
    refine sum_congr rfl fun t ht => ?_
    exact (s.known_y t v).mono (by have := mem_range.mp ht; omega) ω η he
  have hp : unspent (b v) (s.p ω v) (i+1) = unspent (b v) (s.p η v) (i+1) := by
    unfold unspent
    rw [sum_congr (s₁ := range (i+1)) rfl
      (fun t ht => hk t (Nat.le_of_lt_succ (mem_range.mp ht)) v ω η he)]
  simp only [coefficient, factor, hy, hp]

lemma forward_known (k : V → ℕ) (a w b : V → ℝ) (i : ℕ) :
    Known s.X (i+1) (s.forward k a w b i) := by
  intro ω η he
  have hc := s.coefficient_known k a w b i (i+1) (by omega)
    (fun t ht v => (s.known_p t v).mono (by omega))
  refine sum_congr rfl fun v _ => ?_
  simp only [hc v ω η he, s.known_y i v ω η he, s.known_p i v ω η he]

variable [Fintype Ω] {μ : Ω → ℝ} {m : ℕ}

lemma forward_bound (h : Walk μ s.X m s.π s.P s.R) (hβ : 0 ≤ s.β)
    (k : V → ℕ) (ha : ∀ v, 0 ≤ a v) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (b : V → ℝ) (i : ℕ) (ω : Ω) : |s.forward k a w b i ω| ≤ 2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ v, ((s.y ω v i : ℝ) + s.p ω v i))
  · refine sum_le_sum fun v _ => ?_
    rw [abs_mul]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (s.coefficient_bound k ha hw b i ω v))
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (s.p_bounds h hβ i ω v).1, Nat.abs_cast])
  · rw [sum_add_distrib]
    linarith [s.p_sum h i ω, s.y_sum i ω]

lemma forward_delayed (h : Walk μ s.X m s.π s.P s.R) (hu : 0 < s.u)
    (k : V → ℕ) (a w b : V → ℝ) : Delayed μ (s.forward k a w b) m (2*s.u) := by
  intro i hi f _ hf
  obtain ⟨j,hj,_,hp,hm⟩ := s.cut h hu hi
  have hk : Known s.X j f := by
    intro ω η he
    apply hf
    intro t ht
    exact (s.forward_known k a w b t).mono (by omega) ω η he
  simp only [forward, mul_sum]
  rw [sum_comm]
  apply le_of_eq
  refine sum_eq_zero fun v _ => ?_
  have hc := s.coefficient_known k a w b i j hj hp v
  have hg : Known s.X j (fun ω => f ω * s.coefficient k a w b i ω v) :=
    fun ω η he => by simp only [hk ω η he, hc ω η he]
  simpa only [mul_assoc] using hm _ hg v

/-- A single large forward score among budgets from the finite cover. -/
def highForward (k : V → ℕ) (a w : V → ℝ) (m : ℕ) (q L : ℝ) (ω : Ω) : Prop :=
  ∃ f ∈ cover (Option (Option V)) m q,
    L < ∑ i ∈ range m, s.forward k a w (budget s.table q f) i ω

variable {A ρ δ q n : ℝ} {K : ℕ}

lemma forward_tail (h : Walk μ s.X m s.π s.P s.R)
    (hA : 1 ≤ A) (hr : 0 < ρ) (hr1 : ρ ≤ 1) (hn : 1 ≤ n)
    (hcard : (Fintype.card V : ℝ) = n) (hm : (m : ℝ) ≤ A*n)
    (hu : Scale A ρ K s.u δ q) (hβ : s.β = q*δ)
    (k : V → ℕ) (ha : ∀ v, 0 ≤ a v) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) :
    prob μ (s.highForward k a w m q (ρ*n)) ≤ exp (-rate A ρ s.u * n / 2) := by
  let D := Option (Option V)
  have hD : (Fintype.card D : ℝ) ≤ 3*n := by
    simp only [D, Fintype.card_option, Nat.cast_add, Nat.cast_one, hcard]
    linarith
  have hp : 0 ≤ s.β := hβ.symm ▸ mul_nonneg hu.qpos.le hu.delta.le
  apply (h.toLaw.prob_exists (cover D m q) (fun f ω =>
    ρ*n < ∑ i ∈ range m, s.forward k a w (budget s.table q f) i ω)).trans
  apply le_trans (b := ∑ _ ∈ cover D m q, exp (-rate A ρ s.u * n))
  · refine sum_le_sum fun f _ => ?_
    exact delayed_tail h.toLaw hu.pos hA hm hr hr1
      (fun i _ => s.forward_bound h hp k ha hw _ i)
      (s.forward_delayed h hu.pos k a w _)
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (hu.count D m n (by linarith) hD hm)
      (exp_pos _).le).trans_eq
    rw [← exp_add]
    congr 1
    ring

lemma near_budget (h : Walk μ s.X m s.π s.P s.R)
    (hcard : (Fintype.card V : ℝ) = n) (hm : (m : ℝ) ≤ A*n)
    (hr : 0 < ρ) (hu : Scale A ρ K s.u δ q) (hβ : s.β = q*δ) (ω : Ω) :
    ∃ f ∈ cover (Option (Option V)) m q, (∀ v, 0 ≤ budget s.table q f v) ∧
      ∑ v, |(∑ i ∈ range m, s.p ω v i) - budget s.table q f v| ≤ ρ*n := by
  have hp : 0 ≤ s.β := hβ.symm ▸ mul_nonneg hu.qpos.le hu.delta.le
  have hp' (i : ℕ) (_ : i < m) (v : V) :
      0 ≤ s.table (s.row ω i) v ∧ s.table (s.row ω i) v ≤ q*δ := by
    rw [s.row_eq, ← hβ]
    exact s.p_bounds h hp i ω v
  have hm' : (m : ℝ) ≤ A*Fintype.card V := by rwa [hcard]
  obtain ⟨f,hf,hf'⟩ := budget_cover s.table (s.row ω) m hu.qpos hu.qle hu.delta hr
    hu.accuracy hm' hp' (fun i _ => by simp only [s.row_eq]; exact s.p_sum h i ω)
  refine ⟨f,mem_cover hf,?_⟩
  exact ⟨budget_nonneg (s.table_nonneg h) hu.qpos.le f, by simpa only [s.row_eq,hcard] using hf'⟩

private lemma weighted_error {w x y z : ℝ} (hw : 0 ≤ w ∧ w ≤ 1) (hy : 0 ≤ y)
    (h : x ≤ y + z) : w * x ≤ y + w * z := by
  linarith [mul_le_mul_of_nonneg_left h hw.1, mul_le_mul_of_nonneg_right hw.2 hy]

lemma path_bound (h : Walk μ s.X m s.π s.P s.R) (hβ : 0 ≤ s.β)
    (hk : ∀ v, k v ≤ K) (ha : ∀ v, 0 ≤ a v) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) (ω : Ω) :
    excess s.X m k a w ω ≤
      (∑ i ∈ range m, (discarded s.X s.keep m K i ω : ℝ)) +
      2 * (∑ v, |(∑ i ∈ range m, s.p ω v i) - b v|) + s.β * m +
      s.β * ((2*s.u : ℕ) * (K : ℝ)) * Fintype.card V +
      ∑ i ∈ range m, s.forward k a w b i ω := by
  let M (i : ℕ) := (discarded s.X s.keep m K i ω : ℝ)
  let D (v : V) := ∑ i ∈ range m, M i * (hit (s.X i ω) v : ℝ)
  let F (i : ℕ) (v : V) := s.coefficient k a w b i ω v * ((s.y ω v i : ℝ) - s.p ω v i)
  have hv (v : V) : w v * gap (k v) (a v) (visits s.X m ω v) ≤
      D v + 2 * |(∑ i ∈ range m, s.p ω v i) - b v| +
        s.β * (∑ i ∈ range m, s.p ω v i) + s.β * ((2*s.u : ℕ) * (K : ℝ)) +
      ∑ i ∈ range m, F i v := by
    have hy (i : ℕ) (_ : i < m) : s.y ω v i ≤ 1 :=
      (retained_le _ _ _ _ _).trans (hit_le _ _)
    have h1 := potential m (2*s.u) (k v) (visits s.X m ω v) (s.p ω v) (s.y ω v)
      (ha v) (hb v) hβ (fun i _ => s.p_bounds h hβ i ω v) hy (retained_sum_le _ _ _ _ _)
    have h2 : (residual (k v) (s.y ω v) m : ℝ) - ↑(k v - visits s.X m ω v) ≤ D v := by
      rw [sub_le_iff_le_add, add_comm]
      unfold D M y
      exact_mod_cast residual_cost s.X s.keep (hk v) m ω v
    have h3 : s.β * ((2*s.u : ℕ) * (k v : ℝ)) ≤ s.β * ((2*s.u : ℕ) * (K : ℝ)) := by
      gcongr
      exact hk v
    have h4 : 0 ≤ ∑ i ∈ range m, s.p ω v i := sum_nonneg fun i _ => (s.p_bounds h hβ i ω v).1
    have h5 : 0 ≤ D v := by unfold D M; positivity
    simp only [F, coefficient, mul_assoc (w v), ← mul_sum]
    apply weighted_error (hw v) (by positivity)
    linarith
  have hs := sum_le_sum (s := univ) fun v _ => hv v
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  have hd : ∑ v, D v = ∑ i ∈ range m, M i := by
    unfold D
    rw [sum_comm]
    simp [← mul_sum]
  have hp : ∑ v, ∑ i ∈ range m, s.p ω v i ≤ m := by
    rw [sum_comm]
    exact (sum_le_sum fun i _ => s.p_sum h i ω).trans_eq (by simp)
  have hf : ∑ v, ∑ i ∈ range m, F i v = ∑ i ∈ range m, s.forward k a w b i ω := sum_comm
  rw [hd,hf] at hs
  apply hs.trans
  unfold M
  linarith [mul_le_mul_of_nonneg_left hp hβ]

lemma forward_good (h : Walk μ s.X m s.π s.P s.R)
    (hcard : (Fintype.card V : ℝ) = n) (hm : (m : ℝ) ≤ A*n)
    (hr : 0 < ρ) (hu : Scale A ρ K s.u δ q) (hβ : s.β = q*δ)
    (hk : ∀ v, k v ≤ K) (ha : ∀ v, 0 ≤ a v) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (ω : Ω) (hL : ∑ i ∈ range m, (discarded s.X s.keep m K i ω : ℝ) ≤ 2*ρ*n)
    (hf : ¬ s.highForward k a w m q (ρ*n) ω) :
    excess s.X m k a w ω ≤ 6*ρ*n := by
  obtain ⟨f,hf',hb,hb'⟩ := s.near_budget h hcard hm hr hu hβ ω
  have hs : ∑ i ∈ range m, s.forward k a w (budget s.table q f) i ω ≤ ρ*n :=
    le_of_not_gt fun h' => hf ⟨f,hf',h'⟩
  have hp : 0 ≤ s.β := hβ.symm ▸ mul_nonneg hu.qpos.le hu.delta.le
  apply (s.path_bound h hp hk ha hw _ hb ω).trans
  rw [hcard]
  have h0 : 0 ≤ n := hcard ▸ Nat.cast_nonneg _
  have h1 := hu.cost
  rw [← hβ] at h1
  linarith [mul_le_mul_of_nonneg_right h1 h0, mul_le_mul_of_nonneg_left hm hp]

end Forecast

end RangeTail
