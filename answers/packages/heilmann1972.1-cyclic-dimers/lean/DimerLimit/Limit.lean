module

public import DimerLimit.Saturation

@[expose] public section

open Finset

namespace DimerLimit

open Real Filter Topology

variable {P : ℝ → ℝ} {U : ℕ → ℝ → ℝ} {h q : ℕ → ℝ} {r : ℝ}

noncomputable def endpoint (P : ℝ → ℝ) (r : ℝ) :=
  sInf (Set.range (fun μ : ℝ => P μ - r*μ))

def Tail (U : ℕ → ℝ → ℝ) (h q : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℝ, ∀ μ ≥ m, ∀ n : ℕ,
    U n μ - q n * μ - h n ≤ ε

theorem rate_limit (a m : ℕ) : Tendsto (fun k => errorTerm a k m) atTop (𝓝 0) := by
  have b (k : ℕ) : errorTerm a k m ≤ (3/4:ℝ)^k * errorTerm a 0 m := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (rate_decay a k m).trans ?_
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have c := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using c.mul_const (errorTerm a 0 m)) (fun _ => (error_pos _ _ _).le) b

theorem density_limit (conv : ∀ μ, Tendsto (fun n => U n μ) atTop (𝓝 (P μ)))
    (lo : ∀ μ n, h n ≤ U n μ - q n * μ) (up : Tail U h q) :
    ∃ r, Tendsto q atTop (𝓝 r) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε p
  have pe := (show 0 < ε/5 by linarith)
  obtain ⟨m,b⟩ := up _ pe
  have sec := (conv (m+1)).sub (conv m)
  obtain ⟨N,t⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp sec _ pe)
  have approx (n) (hn : N ≤ n) : |q n - (P (m+1) - P m)| < 2*(ε/5) := by
    have z := t n hn
    rw [Real.dist_eq] at z
    obtain ⟨a,c⟩ := abs_lt.mp z
    rw [abs_lt]
    constructor <;> linarith [b m le_rfl n,b (m+1) (by linarith) n,lo (m+1) n,lo m n]
  refine ⟨N,?_⟩
  intro u hu v hv
  obtain ⟨a,c⟩ := abs_lt.mp (approx u hu)
  obtain ⟨a',c'⟩ := abs_lt.mp (approx v hv)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem limiting_upper (conv : ∀ μ, Tendsto (fun n => U n μ) atTop (𝓝 (P μ)))
    (lo : ∀ μ n, h n ≤ U n μ - q n * μ)
    (dens : Tendsto q atTop (𝓝 r))
    {μ ε : ℝ} (b : ∀ n, U n μ - q n * μ - h n ≤ ε) :
    ∀ v, P μ - r * μ - ε ≤ P v - r * v := by
  intro v
  refine le_of_tendsto_of_tendsto'
    (((conv μ).sub (dens.mul_const μ)).sub_const ε)
    ((conv v).sub (dens.mul_const v)) ?_
  intro n
  linarith [lo v n,b n]

theorem common_limit (conv : ∀ μ, Tendsto (fun n => U n μ) atTop (𝓝 (P μ)))
    (lo : ∀ μ n, h n ≤ U n μ - q n * μ) (up : Tail U h q)
    (dens : Tendsto q atTop (𝓝 r)) :
    BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
    Tendsto h atTop (𝓝 (endpoint P r)) ∧
    Tendsto (fun μ => P μ - r*μ) atTop (𝓝 (endpoint P r)) := by
  obtain ⟨m,t⟩ := up 1 one_pos
  have bdd : BddBelow (Set.range (fun μ => P μ - r*μ)) := by
    refine ⟨P m - r*m - 1,?_⟩
    rintro _ ⟨v,rfl⟩
    exact limiting_upper conv lo dens (t m le_rfl) v
  have ub (v : ℝ) : endpoint P r ≤ P v - r*v := csInf_le bdd ⟨v,rfl⟩
  have lb {μ ε : ℝ} (b : ∀ n, U n μ - q n * μ - h n ≤ ε) :
      P μ - r*μ - ε ≤ endpoint P r := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨v,rfl⟩
    exact limiting_upper conv lo dens b v
  refine ⟨bdd,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_⟩
  · intro ε p
    have pe : 0 < ε/3 := by linarith
    obtain ⟨u,f⟩ := up _ pe
    have con := (conv u).sub (dens.mul_const u)
    filter_upwards [Metric.tendsto_nhds.mp con _ pe] with n hn
    rw [Real.dist_eq] at hn
    obtain ⟨a,c⟩ := abs_lt.mp hn
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [lb (f u le_rfl),ub u,f u le_rfl n,lo u n]
  · intro ε p
    obtain ⟨u,f⟩ := up (ε/2) (by linarith)
    filter_upwards [eventually_ge_atTop u] with μ hm
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [lb (f μ hm),ub μ]

end DimerLimit
