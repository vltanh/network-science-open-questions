module

public import LastCycles.LateMixed

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology

variable {K : ℝ} {k : ℕ}

lemma product_error (hg : Simple G) (hl : validList L) (hk : limited k L) (hK : 0 < K) :
    |factorialProduct G L - plant L G| ≤
      (2*K^L.length) * rareEvent (2*k) G + (2/K) * totalSize G L ^ (L.length+1) := by
  have hs := total_pos G L
  by_cases h : thin (2*k) G
  · rw [plant_exact hg h hl hk,sub_self,abs_zero]
    exact add_nonneg (mul_nonneg (by positivity) (rare_range _ _).1) (by positivity)
  have hr : rareEvent (2*k) G = 1 := by simp [rareEvent,indicator,h]
  rw [hr,mul_one]
  refine (abs_sub _ _).trans ((add_le_add (factorial_abs G L) (plant_abs G hl)).trans ?_)
  rcases le_total (totalSize G L) K with hh|hh
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    linarith [pow_le_pow_left₀ hs.le hh L.length]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ hK,pow_succ]
  linarith [mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le L.length)]

lemma prefix_error (d n : ℕ) (S : ℝ) (hl : validList L) (hk : limited k L) (hK : 0 < K) :
    |prefixFactorial d n S L - prefixAvg d n S (plant L)| ≤
      (2*K^L.length)*prefixAvg d n S (rareEvent (2*k)) +
        (2/K)*sizeMoment d n (L.length+1) L := by
  rw [prefixFactorial,← prefix_sub,prefixAvg]
  refine (runTo_abs _ _ _ _ _ _).trans ((runTo_mono (empty_valid d _)
    (fun G hG => product_error hG.simple hl hk hK) _ _ _).trans ?_)
  simp only [runTo_plus,runTo_scale]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (runTo_upper (size_inc L (L.length+1)) _ _ _ _ _) (by positivity))

lemma scaled_error {α : Type} {f g : α → ℝ} {C : ℝ}
    {u : Filter α} (L : ℕ) (hc : 0 < C) (hg : Tendsto g u (𝓝 0))
    (hf : ∀ K : ℝ, 0 < K → ∀ a, |f a| ≤ 2*K^L*g a + 2/K*C) :
    Tendsto f u (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := 4*C/ε
  have hK : 0 < K := by unfold K; positivity
  have hs : 2/K*C = ε/2 := by unfold K; field_simp; norm_num
  have hh := hg.const_mul (2*K^L)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with a ha
  rw [Real.dist_eq,sub_zero]
  exact (hf _ hK _).trans_lt (by linarith)

lemma prefix_product (hd : 2 ≤ d) (hl : validList L) (hs : 0 ≤ S) :
    Tendsto (fun n => prefixFactorial d n S L) atTop (𝓝 (L.map (rateAt d S)).prod) := by
  have hk : limited L.sum L := by
    intro l he; exact List.single_le_sum (fun _ _ => Nat.zero_le _) l he
  obtain ⟨C,hC,hb⟩ := total_bound hd hl (L.length+1)
  have hh := scaled_error (f:=fun n => prefixFactorial d n S L - prefixAvg d n S (plant L))
    L.length hC (rare_limit hd hs (2*L.sum)) (fun K hK n =>
      (prefix_error d n S hl hk hK).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hb n) (by positivity))))
  simpa using hh.add (plant_limit hd hs hl)

lemma mixed_limit (hd : 2 ≤ d) (hl : validList L) :
    Tendsto (fun n => mixed d n L) atTop (𝓝 (L.map (intensity d)).prod) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hn : 0 < ε/3 := by positivity
  obtain ⟨S,hS,hc⟩ := ((late_mixed hd hl _ hn).and
    (Metric.tendsto_nhds.mp (plant_series hd hl) _ hn)).exists
  filter_upwards [hS,Metric.tendsto_nhds.mp (prefix_product hd hl (Nat.cast_nonneg S)) _ hn]
    with n hn ha
  have ht := dist_triangle (mixed d n L) (prefixFactorial d n S L)
    (L.map (intensity d)).prod
  have hu := dist_triangle (prefixFactorial d n S L) (L.map (rateAt d S)).prod
    (L.map (intensity d)).prod
  rw [← Real.dist_eq] at hn
  linarith

end LastCycles
