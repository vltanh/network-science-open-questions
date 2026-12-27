module

public import PairedConcor.Deficit

@[expose] public section
open Finset Filter Topology
open scoped Matrix
noncomputable section

namespace PairedConcor

variable {I : Type} [Fintype I] {R : Matrix I I ℝ}

private lemma geometric_gap {G : ℕ → ℝ} (h : ∀ t, 0 ≤ G t) (hmono : Antitone G)
    {K : ℝ} (hk : 0 < K) {N : ℕ} (ht : ∀ t ≥ N, G t ≤ K * (G t - G (t+1))) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ t, G t ≤ C * r ^ t := by
  let r := K / (K + 1)
  have hr : 0 < r := by unfold r; positivity
  have h1 : r < 1 := by
    unfold r
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let C := G 0 / r ^ N
  have hc : 0 ≤ C := div_nonneg (h 0) (pow_nonneg hr.le _)
  have base : ∀ t ≤ N, G t ≤ C * r ^ t := by
    intro t ht'
    calc
      _ ≤ G 0 := hmono (Nat.zero_le t)
      _ = C * r ^ N := by unfold C; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le h1.le ht') hc
  refine ⟨C, r, hc, hr, h1, ?_⟩
  intro t
  induction t with
  | zero => exact base 0 (Nat.zero_le _)
  | succ t ih =>
    rcases le_or_gt (t+1) N with he | he
    · exact base _ he
    have hd : 0 ≤ G t - G (t+1) := sub_nonneg.mpr (hmono (Nat.le_succ _))
    calc
      _ ≤ G t * r := by
        unfold r
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith [ht t (Nat.le_of_lt_succ he)]
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ih hr.le

private lemma step_rate {A : ℕ → Matrix I I ℝ} (h : ∀ t, Corr (A t))
    (hn : ∀ t, A (t+1) = cosine (A t)) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧
      ∀ t i j, dist (A t i j) (A (t+1) i j) ≤ C * r ^ t := by
  let d := fun t => Classical.choice (h t).resolve
  let F := fun t => energy (A t)
  let n : ℝ := Fintype.card I
  have hp : 0 ≤ n := Nat.cast_nonneg _
  have gain : ∀ t, 2 * (d t).total ≤ n * (F (t+1) - F t) := by
    intro t
    dsimp only [F]
    rw [hn]
    exact (d t).gain (h t)
  have mono : Monotone F := by
    apply monotone_nat_of_le_succ
    intro t
    dsimp only [F]
    rw [hn]
    refine le_trans (le_add_of_nonneg_right ?_) ((d t).ascent (h t))
    exact mul_nonneg (by norm_num)
      (sum_nonneg fun i _ => div_nonneg ((d t).variance_nonneg i) ((h t).pos i).le)
  have hb : BddAbove (Set.range F) := by
    refine ⟨n ^ 2, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact (h t).energy_le
  let T := ⨆ t, F t
  have hT : ∀ t, F t ≤ T := le_ciSup hb
  obtain ⟨N, ht⟩ := deficit h d (tendsto_atTop_ciSup mono hb)
  have bound : ∀ t ≥ N, T - F t ≤ ((N : ℝ) * n + 1) *
      ((T - F t) - (T - F (t+1))) := by
    intro t hN
    have hu : T - F t ≤ 2 * (N : ℝ) * (d t).total := ht t hN
    have hv := mul_le_mul_of_nonneg_left (gain t) (Nat.cast_nonneg (α := ℝ) N)
    linarith [mono (Nat.le_succ t)]
  obtain ⟨C,r,hc,hr,h1,he⟩ := geometric_gap (G := fun t => T - F t)
    (fun t => sub_nonneg.mpr (hT t)) (fun _ _ hle => sub_le_sub_left (mono hle) _)
    (by positivity : 0 < (N : ℝ) * n + 1) bound
  refine ⟨√(n * C), √r, Real.sqrt_nonneg _, Real.sqrt_pos.2 hr,
    by simpa using Real.sqrt_lt_sqrt hr.le h1, ?_⟩
  intro t i j
  rw [dist_comm, Real.dist_eq]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hp hc), pow_right_comm, Real.sq_sqrt hr.le]
  have hm := motion (d t) (h t) i j
  rw [← hn t] at hm
  have hu : F (t+1) - F t ≤ C * r ^ t := (sub_le_sub (hT (t+1)) le_rfl).trans (he t)
  have hv := mul_le_mul_of_nonneg_left hu hp
  linarith [(d t).total_nonneg, gain t]

private lemma geometric_limit {A : ℕ → Matrix I I ℝ} (h : ∀ t, Corr (A t))
    (hn : ∀ t, A (t+1) = cosine (A t)) : ∃ S, Geometric A S := by
  obtain ⟨C,r,hc,hr,h1,he⟩ := step_rate h hn
  have hlim : ∀ i j, ∃ x, Tendsto (fun t => A t i j) atTop (𝓝 x) := by
    intro i j
    apply cauchySeq_tendsto_of_complete
    exact cauchySeq_of_le_geometric r C h1 (fun t => he t i j)
  choose S hs using hlim
  refine ⟨Matrix.of S, hs, C / (1-r), r, div_nonneg hc (by linarith), hr, h1, ?_⟩
  intro t i j
  have hd := dist_le_of_le_geometric_of_tendsto r C h1 (fun k => he k i j) (hs i j) t
  rw [Real.dist_eq, mul_div_right_comm] at hd
  exact hd

private lemma cosine_limit {A : ℕ → Matrix I I ℝ} (h : ∀ t, Corr (A t))
    (hn : ∀ t, A (t+1) = cosine (A t)) {S : Matrix I I ℝ} (hl : Geometric A S) :
    Corr S ∧ cosine S = S := by
  have hdiag : ∀ i, S i i = 1 := by
    intro i
    exact tendsto_nhds_unique (hl.1 i i)
      (by simp only [(h _).2]; exact tendsto_const_nhds)
  have hp : ∀ i, 0 < mass S i := by
    intro i
    rw [mass_eq]
    have hi := single_le_sum (f := fun k => S k i ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ i)
    exact lt_of_lt_of_le (by simp [hdiag]) hi
  have hc : ∀ i j, Tendsto (fun t => cross (A t) i j) atTop (𝓝 (cross S i j)) :=
    fun i j => tendsto_finsetSum univ fun k _ => (hl.1 k i).mul (hl.1 k j)
  have he : cosine S = S := by
    ext i j
    have hden : √(mass S i) * √(mass S j) ≠ 0 :=
      (mul_pos (Real.sqrt_pos.mpr (hp i)) (Real.sqrt_pos.mpr (hp j))).ne'
    have hc' : Tendsto (fun t => cosine (A t) i j) atTop (𝓝 (cosine S i j)) :=
      (hc i j).div ((hc i i).sqrt.mul (hc j j).sqrt) hden
    simp only [← hn] at hc'
    exact tendsto_nhds_unique hc' ((hl.1 i j).comp (tendsto_add_atTop_nat 1))
  exact ⟨he ▸ cosine_corr hp, he⟩

/-- Every cosine orbit of a correlation matrix converges geometrically
to a stationary correlation matrix. See `thm:cosine`. -/
theorem cosine_convergence (h : Corr R) :
    ∃ S, Corr S ∧ Stationary S ∧ Geometric (fun t => cosine^[t] R) S := by
  have hn : ∀ t : ℕ, cosine^[t+1] R = cosine (cosine^[t] R) :=
    fun t => Function.iterate_succ_apply' _ _ _
  obtain ⟨S,hl⟩ := geometric_limit h.iter hn
  obtain ⟨hs,he⟩ := cosine_limit h.iter hn hl
  exact ⟨S, hs, (stationary_iff hs).mp he, hl⟩

end PairedConcor
