module

public import LateClique.SuccessLimit
public import LateClique.Clique

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d k n m j i : ℕ} {η : ℝ}
    {S T : Finset (Fin n)} {G : Graph (Fin n)}
variable {C K B x : ℝ}
open Filter Topology
variable {l : Filter ℕ} {L : ℝ}

lemma strict_constant (h : ((d+1).factorial:ℝ) < 2^(d+1)*L) :
    ((d-1).factorial:ℝ)^(d+1) < regularConstant d L := by
  rw [regularConstant,lt_div_iff₀ (by positivity)]
  push_cast
  rw [mul_pow]
  linarith only [mul_lt_mul_of_pos_left h
    (show (0:ℝ) < ((d-1).factorial:ℝ)^(d+1) by positivity)]

lemma exterior_even_regular (d : ℕ) :
    ∀ᶠ n in evenOrders d, Even (d * (n-(d+1))) := by
  filter_upwards [evenOrders_even d,(eventually_ge_atTop (d+1)).filter_mono (evenOrders_le d)]
    with n hn he
  rw [Nat.mul_sub,Nat.even_sub (Nat.mul_le_mul_left d he)]
  exact iff_of_true hn (Nat.even_mul_succ_self d)

lemma regular_disconnection (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℝ, Filter.Tendsto (fun j : ℕ =>
      (j:ℝ)^(d+1) * tailProb (fullSet (d+1)) (fullSet (d+1)) j)
        Filter.atTop (nhds L) ∧
      ((d-1).factorial:ℝ)^(d+1) < regularConstant d L ∧
      Filter.Tendsto (fun n => conditional n d * (Real.log n)^(d^2-1))
        (evenOrders d) (nhds (regularConstant d L)) ∧
      Filter.Tendsto (fun n => rareRegularShape n d) (evenOrders d) (nhds 1) := by
  obtain ⟨L,hL,ht,hp⟩ := prescribedLaw (Nat.succ_pos d) hd _ (full_target d)
  obtain ⟨R,hr,hq⟩ := cliqueLimit d hd
  have he := tendsto_nhds_unique ht hq
  subst R
  have h₁ := strict_constant hr
  have h₂ : 0 < regularConstant d L := lt_trans (by positivity) h₁
  have h₃ : Tendsto (fun n : ℕ => (log n)^((d+1)*(d-1)) *
      finalMean (V:=Fin n) d (successNumber d (d+1))) (evenOrders d) (𝓝 (regularConstant d L)) := by
    rw [regularConstant]
    push_cast
    exact isolated_count_limit (evenOrders_le d) (exterior_even_regular d)
      (by simpa only [realizes_clique] using hp)
  obtain ⟨h₄,h₅⟩ := event_limit (evenOrders_le d) hd (Nat.succ_pos d) h₂
    (fun _ => regular d) (.of_forall fun _ => regular_source _ _) h₃
  refine ⟨L,ht,h₁,?_,h₅⟩
  rw [Nat.mul_comm (d+1),log_index (by omega)] at h₄
  have h := h₄.div (finishLaw d (by omega)) one_ne_zero
  rw [div_one] at h
  refine h.congr' (.of_forall ?_)
  intro n
  change joint n d * _ / finish n d = joint n d / finish n d * _
  rw [div_mul_eq_mul_div]

end LateClique
