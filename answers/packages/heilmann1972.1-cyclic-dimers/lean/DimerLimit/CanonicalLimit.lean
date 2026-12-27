module

public import DimerLimit.Restrict

@[expose] public section

open Finset

namespace DimerLimit

open Real Filter Topology

theorem count_budget (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, log (N+1) / N ≤ ε := by
  let a := ε/2
  have ha : 0 < a := by unfold a; linarith
  filter_upwards [eventually_gt_atTop ((a-1-log a)/a),eventually_gt_atTop (0:ℝ)] with N h z
  have u := log_le_sub_one_of_pos (show 0 < a*(N+1) by positivity)
  rw [log_mul ha.ne' (by positivity)] at u
  rw [div_lt_iff₀ ha] at h
  rw [div_le_iff₀ z]
  have e : ε = a+a := by unfold a; ring
  rw [e]
  linarith

theorem compact_below {U : ℕ → ℝ → ℝ} {q : ℕ → ℝ} {P : ℝ → ℝ} {r ε : ℝ}
    (conv : ∀ μ, Tendsto (fun n => U n μ) atTop (𝓝 (P μ)))
    (dens : Tendsto q atTop (𝓝 r)) (qpos : ∀ n, 0 ≤ q n) (qu : ∀ n, q n ≤ 1)
    (lip : ∀ n μ α, U n μ ≤ U n α + |α-μ|)
    (bound : BddBelow (Set.range (fun μ => P μ - r*μ))) (t : 0 < ε) (W : ℝ) :
    ∀ᶠ n in atTop, ∀ μ : ℝ, |μ| ≤ W → endpoint P r - ε < U n μ - q n * μ := by
  let δ := ε/3
  have p : 0 < δ := by unfold δ; linarith
  obtain ⟨F,h⟩ := (isCompact_Icc (a := -W) (b := W)).elim_finite_subcover
    (fun x => Metric.ball x δ) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self p⟩)
  have s : ∀ᶠ n in atTop, ∀ α ∈ F, endpoint P r - δ < U n α - q n * α := by
    rw [eventually_all_finset]
    intro α _
    have l : endpoint P r ≤ P α - r*α := csInf_le bound ⟨α,rfl⟩
    exact ((conv α).sub (dens.mul_const α)).eventually (lt_mem_nhds (by linarith))
  filter_upwards [s] with n hn
  intro μ hu
  obtain ⟨α,k⟩ := Set.mem_iUnion.mp (h (abs_le.mp hu))
  obtain ⟨m,a⟩ := Set.mem_iUnion.mp k
  rw [Metric.mem_ball,Real.dist_eq] at a
  have b := mul_le_mul (le_abs_self (μ-α)) (qu n) (qpos n) (abs_nonneg _)
  have e : ε = 3*δ := by unfold δ; ring
  linarith [hn α m,lip n α μ]

variable {I : Type*} [Fintype I] {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {G : ∀ n, Edges (V n)} {c : ∀ n, Finset (V n) → I}
    {b : ∀ n, Finset (V n) → ℝ} {a : ℕ} {j : ℕ → ℕ} {B : ℝ}
    {P : ℝ → ℝ}

/-- Every feasible sequence of dimer counts with a limiting density has
the pressure dual as its limiting entropy. This includes both endpoints. -/
theorem all_sizes (g : ∀ n, Pairs (G n)) (d : ∀ n, Degree (G n) a)
    (o : ∀ n, OrbitClasses (G n) (c n)) (f : ∀ n, ConstantOn (G n) (c n) (b n))
    (h : ∀ n, Box (G n) (b n) B) (pb : 0 ≤ B) (t : ∀ n, (sized (G n) (j n)).Nonempty)
    (conv : ∀ μ, Tendsto (fun n => perSite (G n) (b n) μ) atTop (𝓝 (P μ)))
    (grow : Tendsto (fun n => sizeOfGraph (V n)) atTop atTop)
    {r : ℝ} (dens : Tendsto (fun n => j n / sizeOfGraph (V n)) atTop (𝓝 r)) :
    BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
    Tendsto (fun n => entropy (G n) (b n) (j n)) atTop (𝓝 (endpoint P r)) := by
  classical
  have lo (μ : ℝ) (n : ℕ) : entropy (G n) (b n) (j n) ≤
      perSite (G n) (b n) μ - (j n / sizeOfGraph (V n))*μ := by
    apply sub_nonneg.mp
    rw [norm_loss]
    exact div_nonneg (sub_nonneg.mpr (grand_lower (t n) _ _)) (size_positive _).le
  have bd : BddBelow (Set.range (fun μ => P μ - r*μ)) := by
    refine ⟨-B,?_⟩
    rintro _ ⟨μ,rfl⟩
    exact ge_of_tendsto' ((conv μ).sub (dens.mul_const μ)) (fun n =>
      (canonical_low (g n) (h n) pb (t n)).trans (lo μ n))
  refine ⟨bd,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro z hz
    let ε := (endpoint P r - z)/4
    have p : 0 < ε := by unfold ε; linarith
    have v := (rate_limit a (Fintype.card I)).const_mul ((2:ℝ)^a)
    rw [mul_zero] at v
    obtain ⟨k,hk⟩ := (v.eventually (gt_mem_nhds p)).exists
    obtain ⟨K,pk,u⟩ := move_profile I
    have qu (n : ℕ) : j n / sizeOfGraph (V n) ≤ 1 := by
      obtain ⟨M,hm⟩ := t n
      rw [div_le_iff₀ (size_positive _),one_mul,← (mem_filter.mp hm).2]
      exact Nat.cast_le.mpr (match_size (g n) (sized_sub hm))
    have cmp := compact_below (U := fun n => perSite (G n) (b n))
      conv dens (fun n => div_nonneg (Nat.cast_nonneg _) (size_positive _).le) qu
      (fun n => pressure_lip (g n) (b n)) bd p ((B + limitPrice a k (Fintype.card I))*K)
    filter_upwards [cmp,grow.eventually (count_budget ε p)] with n cn mn
    obtain ⟨μ,hμ,s⟩ := finite_duality (g n) (d n) (o n) (u _ _ _ (g n) (o n))
      pk (f n) (h n) pb (t n) k
    have e : endpoint P r - z = 4*ε := by unfold ε; ring
    change (2:ℝ)^a * errorTerm a k (Fintype.card I) < ε at hk
    linarith [cn μ hμ]
  · intro z hz
    obtain ⟨_,⟨μ,rfl⟩,hμ⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hz
    filter_upwards [((conv μ).sub (dens.mul_const μ)).eventually (gt_mem_nhds hμ)] with n hn
    exact (lo μ n).trans_lt hn

end DimerLimit
