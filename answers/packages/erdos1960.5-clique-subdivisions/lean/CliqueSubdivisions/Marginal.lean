module

public import CliqueSubdivisions.MarginalPositive

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Marginal

variable {D n : ℕ}

/-- Compare to deterministic positive times on each side of the observation scale. -/
private lemma transfer (hD : 4 ≤ D) (s q : ℕ → ℝ) (A : ℝ → ℕ → ℝ)
    (h₀ : ∀ n, 0 ≤ q n) (h₁ : ∀ n, q n ≤ 1)
    (hA : ∀ t, 0 < t → Tendsto (A t) atTop (𝓝 (tail (intensity D t) (D+1))))
    (hcmp : ∀ t, 0 < t → ∀ δ, 0 < δ → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (s n ≤ t - δ → q n ≤ A t n + e n) ∧
        (t + δ ≤ s n → A t n ≤ q n + e n)) :
    (∀ t : ℝ, Tendsto s atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto s atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto s atTop atTop → Tendsto q atTop (𝓝 1)) := by
  let F (t : ℝ) := tail (intensity D t) (D+1)
  have hc (t : ℝ) : Tendsto F (𝓝 t) (𝓝 (F t)) := (tail_continuous _ _).tendsto t
  have lower {z t : ℝ} (ht : 0 < t) (hz : z < F t) {δ : ℝ} (hδ : 0 < δ)
      (hs : ∀ᶠ n in atTop, t + δ ≤ s n) : ∀ᶠ n in atTop, z < q n := by
    obtain ⟨e, he, h⟩ := hcmp t ht δ hδ
    have hlim := (hA t ht).sub he
    rw [sub_zero] at hlim
    filter_upwards [hs, h, hlim.eventually_const_lt hz] with n hn hc ha
    exact ha.trans_le (sub_le_iff_le_add.mpr (hc.2 hn))
  have upper {z t : ℝ} (ht : 0 < t) (hz : F t < z) {δ : ℝ} (hδ : 0 < δ)
      (hs : ∀ᶠ n in atTop, s n ≤ t - δ) : ∀ᶠ n in atTop, q n < z := by
    obtain ⟨e, he, h⟩ := hcmp t ht δ hδ
    have hlim := (hA t ht).add he
    rw [add_zero] at hlim
    filter_upwards [hs, h, hlim.eventually_lt_const hz] with n hn hc ha
    exact (hc.1 hn).trans_lt ha
  have zero (hs : ∀ u : ℝ, 0 < u → ∀ᶠ n in atTop, s n ≤ u) : Tendsto q atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun z hz => Eventually.of_forall fun n => hz.trans_le (h₀ n), ?_⟩
    intro z hz
    have hF : F 0 < z := by
      unfold F
      rwa [tail_zero hD (by omega) le_rfl]
    obtain ⟨t, ht, hz'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (((hc 0).eventually_lt_const hF).filter_mono nhdsWithin_le_nhds)).exists
    exact upper ht hz' (half_pos ht) (hs _ (by linarith only [ht]))
  refine ⟨?_, fun hs => zero (fun u _ => hs.eventually (eventually_le_atBot u)), ?_⟩
  · intro t hs
    by_cases ht : 0 < t
    · apply tendsto_order.mpr
      constructor
      · intro z hz
        have h := (eventually_gt_nhds ht).and ((hc t).eventually_const_lt hz)
        obtain ⟨u, hu, hpos, hz'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[<] t, x < t from
          self_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds)).exists
        refine lower hpos hz' (half_pos (sub_pos.mpr hu)) ?_
        exact (hs.eventually_const_lt (by linarith only [hu])).mono fun _ h => h.le
      intro z hz
      obtain ⟨u, hu, hz'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] t, t < x from self_mem_nhdsWithin).and
        (((hc t).eventually_lt_const hz).filter_mono nhdsWithin_le_nhds)).exists
      refine upper (ht.trans hu) hz' (half_pos (sub_pos.mpr hu)) ?_
      exact (hs.eventually_lt_const (by linarith only [hu])).mono fun _ h => h.le
    rw [tail_zero hD (by omega) (not_lt.mp ht)]
    exact zero fun _ hu => (hs.eventually_lt_const ((not_lt.mp ht).trans_lt hu)).mono fun _ h => h.le
  intro hs
  apply tendsto_order.mpr
  refine ⟨?_, fun z hz => Eventually.of_forall fun n => (h₁ n).trans_lt hz⟩
  intro z hz
  obtain ⟨t, ht, hz'⟩ := ((eventually_gt_atTop 0).and
    ((tail_atTop hD (D+1)).eventually_const_lt hz)).exists
  exact lower ht hz' zero_lt_one (hs.eventually (eventually_ge_atTop _))

private lemma prefix_comparison (hn : 0 < n) (m : ℕ) {P : EdgeSet n → Prop} (hP : Monotone P)
    (t δ : ℝ) :
    let q := prob uniformOrder (fun π => P (reveal π m))
    let w : EdgeSet n → ℝ := independent (edgeProb n D t)
    let e := prob w (fun S => δ ≤ |rescaled n D S.card - t|)
    (rescaled n D m ≤ t - δ → q ≤ prob w P + e) ∧
    (t + δ ≤ rescaled n D m → prob w P ≤ q + e) := by
  let F (k : ℕ) := prob uniformOrder (fun π => P (reveal π k))
  let G (S : EdgeSet n) := F S.card
  let E (S : EdgeSet n) := δ ≤ |rescaled n D S.card - t|
  have hF : Monotone F := fun _ _ h =>
    prob_mono uniform_nonneg fun π => hP (reveal_mono π h)
  have hu (k : ℕ) : F k ≤ 1 := prob_one uniform_nonneg (uniform_sum _) _
  have hl (k : ℕ) : 0 ≤ F k := prob_nonneg uniform_nonneg _
  dsimp only
  rw [random_prefix (edgeProb n D t) P]
  constructor
  · intro hs
    have h := mixture_le (edge_nonneg n D t) E (fun _ => F m) G
      (fun _ => hu _) (fun _ => hl _) (by
        intro S hS
        have hgood := (abs_lt.mp (lt_of_not_ge hS)).1
        apply hF
        apply (Nat.cast_le (α := ℝ)).mp
        apply (rescaled_strict hn D).le_iff_le.mp
        linarith only [hs, hgood])
    rw [← sum_mul, independent_sum, one_mul] at h
    exact h
  intro hs
  have h := mixture_le (edge_nonneg n D t) E G (fun _ => F m)
    (fun _ => hu _) (fun _ => hl _) (by
      intro S hS
      have hgood := (abs_lt.mp (lt_of_not_ge hS)).2
      apply hF
      apply (Nat.cast_le (α := ℝ)).mp
      apply (rescaled_strict hn D).le_iff_le.mp
      linarith only [hs, hgood])
  rw [← sum_mul, independent_sum, one_mul] at h
  exact h

end Marginal

theorem fixed_marginal (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hs : PositiveSimplicity D) (hr : PositiveRouting D) (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  apply Marginal.transfer hD _ _ (fun t n => prob (independent (edgeProb n D t))
    (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1)))))
    (fun _ => prob_nonneg uniform_nonneg _)
    (fun _ => prob_one uniform_nonneg (uniform_sum _) _)
    (fun t ht => positive_clique_limit D hD t ht hp hs hr)
  intro t ht δ hδ
  refine ⟨fun n => prob (independent (edgeProb n D t))
    (fun S : EdgeSet n => δ ≤ |rescaled n D S.card - t|), ?_, ?_⟩
  · have h := (clock_concentration D hD t ht).div_const (δ^2)
    rw [zero_div] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => prob_nonneg (edge_nonneg n D t) _)
      (fun n => prob_sq_bound (edge_nonneg n D t) (fun S => rescaled n D S.card - t) hδ)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Marginal.prefix_comparison hn (m n) (occurs_mono _) t δ

theorem independent_marginal (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hs : PositiveSimplicity D) (hr : PositiveRouting D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  have hw (n : ℕ) := independent_nonneg (n := n.choose 2) (hprob n).1 (hprob n).2
  apply Marginal.transfer hD _ _ (fun t n => prob (independent (edgeProb n D t))
    (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1)))))
    (fun n => prob_nonneg (hw n) _)
    (fun n => prob_one (hw n) (independent_sum _ _) _)
    (fun t ht => positive_clique_limit D hD t ht hp hs hr)
  intro t ht δ hδ
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards [edge_scale D hD t ht, eventually_gt_atTop 0] with n he hn
  have hscale : StrictMono (fun a : ℝ => ((n:ℝ)*a-1) * (n:ℝ)^(1/(D:ℝ))) := by
    intro a b h
    exact mul_lt_mul_of_pos_right
      (sub_lt_sub_right (mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < n)) _)
      (by positivity)
  simp only [add_zero]
  constructor
  · intro h
    exact independent_mono (hprob n).1 (hscale.le_iff_le.mp
      ((h.trans (sub_le_self _ hδ.le)).trans he.ge)) (edgeProb_mem n D t).2 _ (occurs_mono _)
  intro h
  exact independent_mono (edgeProb_mem n D t).1 (hscale.le_iff_le.mp
    (he.le.trans ((le_add_of_nonneg_right hδ.le).trans h))) (hprob n).2 _ (occurs_mono _)

end

end CliqueSubdivisions
