module

public import FiberBound.AxisDebit
public import FiberBound.AxisBalance

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Tariff

open Triple

open Lists

def expense (C : Cells) (v : Point) : ℝ :=
  19*degree C v + 30*(if witness C v then 1 else 0) - 30*(if record C v then 1 else 0)

lemma expense_local : localValue expense := by
  intro C D x h v
  simp only [expense,degree_local _ _ _ h,shift_witness h,shift_record h]

lemma within (C : Cells) (hc : cells C) : average C expense ≤ 104 := by
  have hs : ∑ v ∈ C origin, degree C v = 2 * (edgeCount A₀ (C origin) 1 : ℝ) := by
    rw [←total_edges]
    exact sum_congr rfl fun v hv => by rw [degree,hc.2 _ _ hv]
  have hw : ∀ P : Point → Prop, (∑ v ∈ C origin, if P v then (1:ℝ) else 0) =
      ((C origin).filter P).card := by
    intro P
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [average,div_le_iff₀ (hc.card_pos _)]
  simp only [expense,sum_sub_distrib,sum_add_distrib,←mul_sum,hs,hw]
  have he : 19*(edgeCount A₀ (C origin) 1:ℝ) + 15*((C origin).filter (witness C)).card ≤
      52*((C origin).card:ℝ) + 15*((C origin).filter (record C)).card :=
    by exact_mod_cast total C hc origin
  linarith

lemma cancels {Ω : Type} [Fintype Ω] {C : Ω → Cells} (h : valid C) :
    (∑ ω, if witness (C ω) origin then (1:ℝ) else 0) =
    ∑ ω, if record (C ω) origin then (1:ℝ) else 0 := by
  obtain ⟨τ,hτ⟩ := h.2 (horiz^2)
  have he : shift (horiz^2) (prior origin) = origin := by simp [prior,shift_apply,origin]
  rw [←Equiv.sum_comp τ (fun ω => if record (C ω) origin then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro ω _
  have hh := shift_record (hτ ω) (prior origin)
  rw [he] at hh
  by_cases hm : witness (C ω) origin
  · exact (ite_eq_left hm).trans (ite_eq_left (hh.mpr hm)).symm
  exact (ite_eq_right hm).trans (ite_eq_right (mt hh.mp hm)).symm

lemma list_bound {b : ℝ} (hb : b ∈ Virtual.periodic (adjacent A₀) frame) :
    b ≤ 104/19 := by
  obtain ⟨Ω,i,hn,C,hc,rfl⟩ := extract hb
  have h := sum_le_sum (s:=univ) (fun ω _ => within (C ω) (hc.1 ω))
  rw [balance hc expense_local,sum_const,card_univ,nsmul_eq_mul] at h
  simp only [expense,sum_sub_distrib,sum_add_distrib,←mul_sum,cancels hc] at h
  rw [outcome,div_le_iff₀ (by positivity)]
  linarith

end Tariff

open Triple

/-- Companion Proposition 27 `prop:chargeUpper`.
Balancing the charges on horizontal pieces gives the upper bound 104/19. -/
theorem chargeUpper :
    let A : Finset ℕ := {0,1,3}
    ∀ b ∈ bondScores (adjacent A) frame (jumps A), b ≤ 104/19 := by
  obtain ⟨b,hb,hp,_⟩ := tilingCriterion A₀ (by simp [A₀]) (by decide)
  exact fun _ hz => (hb.1 hz).trans (hp.2 fun _ hm => Tariff.list_bound hm)

end Axis

end FiberBound
