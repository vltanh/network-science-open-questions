module

public import CliqueSubdivisions.Hit
public import CliqueSubdivisions.Profile

/-! The clique threshold under fixed and independent edge counts. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

private theorem positive_choice {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ t, 0 < t ∧ P t :=
  ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

private theorem endpoints {D : ℕ} (hD : 4 ≤ D) (s g : ℕ → ℝ) (A : ℝ → ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1)
    (ht : ∀ t, 0 < t → Tendsto (A t) atTop (𝓝 (tail (intensity D t) (D+1))))
    (hl : ∀ t, 0 < t → ∀ᶠ n in atTop, s n ≤ t → g n ≤ A t n)
    (hu : ∀ t, 0 < t → ∀ᶠ n in atTop, t ≤ s n → A t n ≤ g n) :
    (Tendsto s atTop atBot → Tendsto g atTop (𝓝 0)) ∧
    (Tendsto s atTop atTop → Tendsto g atTop (𝓝 1)) := by
  constructor
  · intro hs
    apply tendsto_order.mpr
    refine ⟨fun z hz => Eventually.of_forall fun n => hz.trans_le (h0 n),?_⟩
    intro z hz
    have hc := ((tail_continuous D (D+1)).continuousAt (x := 0)).tendsto
    obtain ⟨t,hpos,hz'⟩ := positive_choice (hc.eventually_lt_const
      (show tail (intensity D 0) (D+1) < z by rw [tail_zero hD (by omega) le_rfl]; exact hz))
    filter_upwards [hl t hpos,hs.eventually (eventually_le_atBot t),
      (ht t hpos).eventually_lt_const hz'] with n h2 h3 h4
    exact (h2 h3).trans_lt h4
  · intro hs
    apply tendsto_order.mpr
    refine ⟨?_,fun z hz => Eventually.of_forall fun n => (h1 n).trans_lt hz⟩
    intro z hz
    obtain ⟨t,hpos,hz'⟩ := ((eventually_gt_atTop 0).and
      ((tail_atTop hD (D+1)).eventually_const_lt hz)).exists
    filter_upwards [hu t hpos,hs.eventually (eventually_ge_atTop t),
      (ht t hpos).eventually_const_lt hz'] with n h2 h3 h4
    exact h4.trans_le (h2 h3)

theorem fixed_edge_endpoints (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (m : ℕ → ℕ) :
    (Tendsto (fun n => rescaled n D (m n)) atTop atBot →
      Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
        occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))) atTop (𝓝 0)) ∧
    (Tendsto (fun n => rescaled n D (m n)) atTop atTop →
      Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
        occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))) atTop (𝓝 1)) := by
  apply endpoints hD _ _ (fun t n => prob uniformOrder (fun π : Ordering n =>
    byTime D (occurs (⊤ : SimpleGraph (Fin (D+1)))) π t))
    (fun _ => prob_nonneg uniform_nonneg _)
    (fun _ => prob_one uniform_nonneg (uniform_sum _) _)
    (fun t _ => clique_hit_limit D hD B hm L hp (fun _ => t) t tendsto_const_nhds)
  · intro t _
    filter_upwards [eventually_gt_atTop 0] with n hn ht
    exact prob_mono uniform_nonneg fun _ => byTime_of_step hn ht
  · intro t _
    filter_upwards [eventually_gt_atTop 0] with n hn ht
    exact prob_mono uniform_nonneg fun _ => step_of_byTime hn (occurs_mono _) ht

private theorem prefix_compare {D : ℕ} (hn : 0 < n) {P : EdgeSet n → Prop} (hP : Monotone P)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (x δ : ℝ) :
    prob uniformOrder (fun π => byTime D P π (x - δ)) ≤ prob (independent p) P +
      prob (independent p) (fun S : EdgeSet n => δ ≤ |rescaled n D S.card - x|) ∧
    prob (independent p) P ≤ prob uniformOrder (fun π => byTime D P π (x + δ)) +
      prob (independent p) (fun S : EdgeSet n => δ ≤ |rescaled n D S.card - x|) := by
  let E (S : EdgeSet n) := δ ≤ |rescaled n D S.card - x|
  let F (S : EdgeSet n) := prob uniformOrder (fun π => P (reveal π S.card))
  let G (u : ℝ) := prob uniformOrder (fun π => byTime D P π u)
  have hw := independent_nonneg (n := n.choose 2) hp.1 hp.2
  rw [random_prefix p P]
  constructor
  · have h := mixture_le hw E (fun _ => G (x-δ)) F
      (fun _ => prob_one uniform_nonneg (uniform_sum _) _)
      (fun _ => prob_nonneg uniform_nonneg _) (by
        intro S hs
        apply prob_mono uniform_nonneg
        intro π hπ
        have hs' := (abs_lt.mp (lt_of_not_ge hs)).1
        exact step_of_byTime hn hP (by linarith) hπ)
    rw [← sum_mul,independent_sum,one_mul] at h
    exact h
  · have h := mixture_le hw E F (fun _ => G (x+δ))
      (fun _ => prob_one uniform_nonneg (uniform_sum _) _)
      (fun _ => prob_nonneg uniform_nonneg _) (by
        intro S hs
        apply prob_mono uniform_nonneg
        intro π hπ
        have hs' := (abs_lt.mp (lt_of_not_ge hs)).2
        exact byTime_of_step hn (by linarith) hπ)
    rw [← sum_mul,independent_sum,one_mul] at h
    exact h

theorem independent_edge_limit (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) (x : ℝ)
    (ht : Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop (𝓝 x)) :
    Tendsto (fun n => prob (independent (p n))
        (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1)))))
      atTop (𝓝 (tail (intensity D x) (D+1))) := by
  have hw (n : ℕ) := independent_nonneg (n := n.choose 2) (hprob n).1 (hprob n).2
  have hbad (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n =>
      prob (independent (p n)) (fun S : EdgeSet n => δ ≤ |rescaled n D S.card - x|))
      atTop (𝓝 0) := by
    have h := (independent_concentration D hD p x ht).div_const (δ^2)
    rw [zero_div] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => prob_nonneg (hw n) _)
      (fun n => prob_sq_bound (hw n) (fun S => rescaled n D S.card - x) hδ)
  have hh (t : ℝ) := clique_hit_limit D hD B hm L hp (fun _ => t) t tendsto_const_nhds
  let H := (⊤ : SimpleGraph (Fin (D+1)))
  have hcmp (n : ℕ) (hn : 0 < n) (δ : ℝ) :=
    prefix_compare (D := D) hn (occurs_mono H) (hprob n) x δ
  have hc := ((tail_continuous D (D+1)).continuousAt (x := x)).tendsto
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have h : Tendsto (fun δ : ℝ => x - δ) (𝓝 0) (𝓝 x) := by
      simpa using (show Tendsto (fun y : ℝ => y) (𝓝 0) (𝓝 0) from tendsto_id).const_sub x
    obtain ⟨δ,hδ,hz'⟩ := positive_choice ((hc.comp h).eventually_const_lt hz)
    have ht' := (hh (x-δ)).sub (hbad δ hδ)
    rw [sub_zero] at ht'
    filter_upwards [ht'.eventually_const_lt hz',eventually_gt_atTop 0] with n h1 hn
    exact h1.trans_le (sub_le_iff_le_add.mpr (hcmp n hn δ).1)
  · intro z hz
    have h : Tendsto (fun δ : ℝ => x + δ) (𝓝 0) (𝓝 x) := by
      simpa using (show Tendsto (fun y : ℝ => y) (𝓝 0) (𝓝 0) from tendsto_id).const_add x
    obtain ⟨δ,hδ,hz'⟩ := positive_choice ((hc.comp h).eventually_lt_const hz)
    have ht' := (hh (x+δ)).add (hbad δ hδ)
    rw [add_zero] at ht'
    filter_upwards [ht'.eventually_lt_const hz',eventually_gt_atTop 0] with n h1 hn
    exact (hcmp n hn δ).2.trans_lt h1

theorem independent_edge_endpoints (D : ℕ) (hD : 4 ≤ D)
    (B : ∀ n, ℝ → EdgeSet n → Prop) (hm : CoreMoments D B)
    (L : ℕ → ℕ → ℕ) (hp : ProfileControl (⊤ : SimpleGraph (Fin (D+1))) D L)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    (Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop atBot →
      Tendsto (fun n => prob (independent (p n))
        (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))) atTop atTop →
      Tendsto (fun n => prob (independent (p n))
        (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))) atTop (𝓝 1)) := by
  let H := (⊤ : SimpleGraph (Fin (D+1)))
  have hw (n : ℕ) := independent_nonneg (n := n.choose 2) (hprob n).1 (hprob n).2
  have hscale (n : ℕ) (hn : 0 < n) : StrictMono (fun q : ℝ =>
      ((n:ℝ)*q-1) * (n:ℝ)^(1/(D:ℝ))) := by
    intro q r h
    exact mul_lt_mul_of_pos_right
      (sub_lt_sub_right (mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < n)) _)
      (by positivity)
  apply endpoints hD _ _ (fun t n =>
    prob (independent (edgeProb n D t)) (occurs (n := n) H))
    (fun n => prob_nonneg (hw n) _)
    (fun n => prob_one (hw n) (independent_sum _ _) _)
  · intro t h
    apply independent_edge_limit D hD B hm L hp _ (fun n => edgeProb_mem n D t) t
    exact tendsto_const_nhds.congr' ((edge_scale D hD t h).mono fun _ h' => h'.symm)
  · intro t h
    filter_upwards [edge_scale D hD t h,eventually_gt_atTop 0] with n he hn ht
    exact independent_mono (hprob n).1 ((hscale n hn).le_iff_le.mp (ht.trans he.ge))
      (edgeProb_mem n D t).2 _ (occurs_mono _)
  · intro t h
    filter_upwards [edge_scale D hD t h,eventually_gt_atTop 0] with n he hn ht
    exact independent_mono (edgeProb_mem n D t).1 ((hscale n hn).le_iff_le.mp (he.le.trans ht))
      (hprob n).2 _ (occurs_mono _)

end

end CliqueSubdivisions
