module

public import LateClique.OutsideLaw

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

lemma evenOrders_nontrivial (d : ℕ) : (evenOrders d).NeBot := by
  have h : Tendsto (fun n : ℕ => 2*n) atTop (evenOrders d) := by
    refine tendsto_inf.mpr ⟨tendsto_atTop_mono (fun n : ℕ => ?_) tendsto_id,?_⟩
    · change n ≤ 2*n
      omega
    apply tendsto_principal.mpr
    exact .of_forall fun n => (even_two_mul n).mul_left d
  exact h.neBot

lemma log_scaled_ratio {d k : ℕ} {a b : ℕ → ℝ} {u v : ℝ}
    (ha : Tendsto (fun n => a n * (log n)^k) (evenOrders d) (𝓝 u))
    (hb : Tendsto (fun n => b n * (log n)^k) (evenOrders d) (𝓝 v)) (hv : 0 < v) :
    Tendsto (fun n => a n / b n) (evenOrders d) (𝓝 (u/v)) := by
  refine (ha.div hb hv.ne').congr' ?_
  filter_upwards [(eventually_gt_atTop (1:ℕ)).filter_mono (evenOrders_le d)] with n hn
  have hp : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  exact mul_div_mul_right _ _ (pow_pos hp _).ne'

/-- Labelled shape given a regular finish and at least k vertices outside the largest component.
See `cor:conditional`. -/
theorem conditionedOutside (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hs : (shapes d k).Nonempty) :
    (evenOrders d).NeBot ∧
      (∀ᶠ n in evenOrders d, 0 < finish n d ∧ 0 < outsideTail n d k) ∧
      Filter.Tendsto (fun n => outsideMass n d k / outsideTail n d k)
        (evenOrders d) (nhds 1) ∧
      ∃ L : EdgeSet k → ℝ, ∀ F ∈ shapes d k, 0 < L F ∧
        Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb F F j)
          Filter.atTop (nhds (L F)) ∧
        Filter.Tendsto (fun n => outsideShape n d F / outsideTail n d k)
          (evenOrders d) (nhds (L F / ∑ H ∈ shapes d k, L H)) := by
  obtain ⟨_,A,hA,hm,ht⟩ := outsideLaw d k hd hk
  have hpos (F : EdgeSet k) (hF : F ∈ shapes d k) : 0 < A F := by
    obtain ⟨l,hl,_,eq,_⟩ := hA F hF
    rw [eq]
    positivity
  have hp := sum_pos hpos hs
  refine ⟨evenOrders_nontrivial d,?_,?_,?_⟩
  · filter_upwards [(finishLaw d (by omega)).eventually (lt_mem_nhds zero_lt_one),
        ht.eventually (lt_mem_nhds hp)] with n hn he
    exact ⟨hn,pos_of_mul_pos_left he (pow_nonneg (Real.log_natCast_nonneg n) _)⟩
  · simpa only [div_self hp.ne'] using log_scaled_ratio hm ht hp
  let c : ℝ := (2*((d-1).factorial:ℝ))^k / k.factorial
  have hc : 0 < c := by unfold c; positivity
  refine ⟨fun F => A F / c,?_⟩
  intro F hf
  obtain ⟨l,hl,hL,eq,htF⟩ := hA F hf
  have he : A F / c = l := by
    rw [eq]
    unfold c
    field_simp
  refine ⟨div_pos (hpos F hf) hc,by simpa only [he] using hL,?_⟩
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,mul_div_mul_right _ _ (inv_ne_zero hc.ne')]
  exact log_scaled_ratio htF ht hp

end LateClique
