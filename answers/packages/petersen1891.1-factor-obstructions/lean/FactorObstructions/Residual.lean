module

public import FactorObstructions.Series

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {d R b : ℝ} {p : V → ℝ} {K : Finset E} {z : E → ℝ}

/-- Total cost left in a series class after subtracting endpoint prices. -/
noncomputable def residual (G : Graph V E) (d : ℝ) (w : E → ℝ) (p : V → ℝ)
    (K : Finset E) : ℝ :=
  (∑ e ∈ K, w e) - ∑ v ∈ G.full d, p v * (G.star v ∩ K).card

noncomputable def distance (G : Graph V E) (d : ℝ) (w : E → ℝ) (p : V → ℝ) : ℝ :=
  ∑ K ∈ univ.image G.series, |G.residual d w p K|

noncomputable def fee (G : Graph V E) (d : ℝ) (z : E → ℝ) (p : V → ℝ)
    (K : Finset E) : ℝ :=
  ∑ v ∈ G.full d, p v * ∑ e ∈ G.star v ∩ K, z e

lemma partition_price (G : Graph V E) (d : ℝ) (z w : E → ℝ) (p : V → ℝ) :
    weight w z - (∑ v ∈ G.full d, p v * ∑ e ∈ G.star v, z e) =
      ∑ K ∈ univ.image G.series, ((∑ e ∈ K, w e * z e) - G.fee d z p K) := by
  have hs (v) := G.partition z (G.star v)
  unfold weight fee
  rw [G.partition _ univ,sum_sub_distrib]
  simp only [hs,mul_sum,univ_inter]
  rw [sum_comm (s := G.full d)]

lemma paired.residual_change (hz : G.paired z) (d : ℝ) (p : V → ℝ) (e : E) :
    (∑ a ∈ G.series e, w a * z a) - G.fee d z p (G.series e) =
      G.residual d w p (G.series e) * z e := by
  unfold fee residual
  rw [sub_mul,sum_mul,sum_mul]
  congr 1
  · exact sum_congr rfl fun a ha => by rw [hz.equal ha]
  exact sum_congr rfl fun v _ => by rw [hz.star_value,mul_assoc]

lemma distance_bound (hp : ∀ v, 0 ≤ p v) (hz : G.Down (G.full d) z)
    (hb : InBox z b) :
    weight w z ≤ G.distance d w p * b := by
  have hu : (∑ v ∈ G.full d, p v * ∑ e ∈ G.star v, z e) ≤ 0 :=
    sum_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos (hp _) (hz.2 v hv)
  refine le_trans (b := weight w z - ∑ v ∈ G.full d, p v * ∑ e ∈ G.star v, z e)
    (by linarith) ?_
  rw [partition_price,distance,sum_mul]
  refine sum_le_sum fun K hK => ?_
  obtain ⟨e,_,rfl⟩ := mem_image.mp hK
  rw [hz.1.residual_change]
  exact (le_abs_self _).trans (by rw [abs_mul]
                                  exact mul_le_mul_of_nonneg_left
                                    (abs_le.mpr (hb.2 _)) (abs_nonneg _))

lemma Controlled.close (hd : 0 < d) (hw : G.Controlled (G.full d) w R) :
    ∃ p, (∀ v, 0 ≤ p v) ∧ G.distance d w p ≤ R := by
  obtain ⟨p,hp,he⟩ := hw.prices fun _ hv => (mem_full.mp hv).symm ▸ hd
  let z (e) := if 0 ≤ G.residual d w p (G.series e) then (1 : ℝ) else -1
  have hz : G.paired z := by
    intro S a b hn hc
    have hk : b ∈ G.series a := mem_series.mpr (.rel _ _ ⟨hn,S,hc⟩)
    simp only [z,series_eq hk]
  have hb : InBox z 1 := ⟨zero_le_one,fun e => by unfold z; split <;> norm_num⟩
  have he' := he _ _ hz hb
  rw [mul_one, ← sub_le_iff_le_add, partition_price] at he'
  refine ⟨p,hp,le_trans (le_of_eq ?_) he'⟩
  refine sum_congr rfl fun K hK => ?_
  obtain ⟨e,_,rfl⟩ := mem_image.mp hK
  rw [hz.residual_change]
  conv => rhs; arg 2; unfold z
  split
  · exact (abs_of_nonneg ‹_›).trans (mul_one _).symm
  · exact (abs_of_neg (lt_of_not_ge ‹_›)).trans (mul_neg_one _).symm

/-- Duality for the total absolute error in the series class prices. -/
theorem controlled_iff (hd : 0 < d) (w : E → ℝ) (R : ℝ) :
    G.Controlled (G.full d) w R ↔ ∃ p, (∀ v, 0 ≤ p v) ∧ G.distance d w p ≤ R := by
  refine ⟨fun h => h.close hd,?_⟩
  rintro ⟨p,hp,he⟩ z b hz hb
  exact (distance_bound hp hz hb).trans (mul_le_mul_of_nonneg_right he hb.1)

end FactorObstructions.Graph
