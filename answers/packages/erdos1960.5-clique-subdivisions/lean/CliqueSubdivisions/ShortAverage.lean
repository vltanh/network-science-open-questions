module

public import CliqueSubdivisions.ShortStage

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {a : α} {i j : I}
variable {D A N K b T J c t k d h : ℕ} {lam τ ρ : ℝ}

variable {S Y : Finset I}

def outcome (U W : Finset I) (x y z : ℝ) (j : I) :=
  if j ∈ U then if j ∈ W then y else x else z

omit [Fintype I] in
lemma outcomes (hU : U ⊆ S) (hW : Y ⊆ U) (x y z : ℝ) :
    ∑ j ∈ S, outcome U Y x y z j =
      ((U.card:ℝ)-Y.card)*x + Y.card*y + ((S.card:ℝ)-U.card)*z := by
  have h₁ : S.filter (· ∈ U) = U := by ext i; simp [and_iff_right_of_imp (@hU i)]
  have h₂ : U.filter (· ∈ Y) = Y := by ext i; simp [and_iff_right_of_imp (@hW i)]
  have h₃ : S.filter (· ∉ U) = S \ U := by ext; simp
  have h₄ : U.filter (· ∉ Y) = U \ Y := by ext; simp
  unfold outcome
  rw [sum_ite,h₁,sum_ite,h₂,h₃,h₄]
  simp only [sum_const,nsmul_eq_mul,card_sdiff_of_subset hU,card_sdiff_of_subset hW,
    Nat.cast_sub (card_le_card hU),Nat.cast_sub (card_le_card hW)]
  ring

lemma big_sub (f : I → V) (U : Finset I) : big f U ⊆ U := sdiff_subset

def forecast (f : I → V) (U : Finset I) (Q : ℝ) (d k h : ℕ) :=
  outcome U (big f U) (potential Q d k (h+1))
    (potential Q d (k+1) (h+2)) (collision Q d k h)

lemma Rates.drift_le (hr : Rates A b lam ρ f S U) (hb : Budget D A N K b T J lam τ ρ)
    (d : ℕ) (hh : h < k) :
    ∑ j ∈ S, forecast f U (base lam τ) d k h j ≤
      S.card * potential (base lam τ) d k h := by
  have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr hr.pos
  have h₁ : (U.card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card hr.sub)
  have h₂ : ((big f U).card:ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card (big_sub f U))
  have hm := drift (p := (big f U).card/(S.card:ℝ))
    (q := ((S.card:ℝ)-U.card)/S.card) hb.drift hb.small hb.rate hb.slow
    ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact hr.fresh))
    (div_nonneg (sub_nonneg.mpr h₁) hp.le)
    (((div_le_iff₀ hp).mpr (by rw [mul_comm]; exact hr.hit)).trans hb.rare)
    (by rw [← add_div,div_le_iff₀ hp]; linarith only [h₂]) d hh
  unfold forecast
  rw [outcomes hr.sub (big_sub _ _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm hp.le)
  field_simp
  ring

/-- The future-port term covers a collision with any unstarted arm.
The term r is one for the last shallow slots of each layer. -/
def charge (f : I → V) (U Y : Finset I) (b : ℕ) (Q e C r : ℝ) (d k h : ℕ) (j : I) :=
  C + (if j ∈ Y then (1:ℝ) else 0) + (if j ∈ U then 0 else 1/(b:ℝ)+r) +
  e * forecast f U Q d k h j

lemma Rates.mean (hr : Rates A b lam ρ f S U) (hb : Budget D A N K b T J lam τ ρ)
    (hy : Y.card ≤ A) {e r : ℝ} (he : 0 ≤ e) (h₀ : 0 ≤ r)
    (C : ℝ) (d : ℕ) (hh : h < k) :
    ∑ j ∈ S, charge f U Y b (base lam τ) e C r d k h j ≤
      S.card * (C + 2*ρ/b + ρ*r + e * potential (base lam τ) d k h) := by
  have hp := hb.positive
  have gh : (∑ j ∈ S, if j ∈ Y then (1:ℝ) else 0) ≤ S.card * (ρ/b) := by
    rw [sum_boole,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hg : (S.filter (· ∈ Y)).card ≤ A := (card_le_card
      (show S.filter (· ∈ Y) ⊆ Y from fun _ hj => (mem_filter.mp hj).2)).trans hy
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (Nat.cast_nonneg b)).trans hr.guard
  have hc : (∑ j ∈ S, if j ∈ U then (0:ℝ) else 1/b+r) ≤ S.card*ρ*(1/b+r) := by
    rw [sum_ite,sum_const_zero,zero_add,sum_const,nsmul_eq_mul,
      show S.filter (· ∉ U) = S \ U by ext; simp,card_sdiff_of_subset hr.sub,
      Nat.cast_sub (card_le_card hr.sub)]
    exact mul_le_mul_of_nonneg_right hr.hit (by positivity)
  unfold charge
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  refine (add_le_add (add_le_add (add_le_add le_rfl gh) hc)
    (mul_le_mul_of_nonneg_left (hr.drift_le hb d hh) he)).trans_eq ?_
  ring

lemma forecast_nonneg (f : I → V) (U : Finset I) {Q : ℝ} (hq : 1 ≤ Q)
    (d k h : ℕ) (j : I) : 0 ≤ forecast f U Q d k h j := by
  unfold forecast outcome
  split_ifs
  · exact potential_nonneg hq _ _ _
  · exact potential_nonneg hq _ _ _
  exact add_nonneg (potential_nonneg hq _ _ _) (by have := weight_nonneg k; positivity)

lemma forecast_bound (hb : Budget D A N K b T J lam τ ρ) (hh : h < k)
    {k' h' : ℕ}
    (hc : j ∈ clean f U → k' = k ∧ h' = h+1)
    (hp : j ∈ big f U → k' = k+1 ∧ h' = h+2)
    (hq : j ∉ U → k ≤ k'+2 ∧ k' < k ∧ h' ≤ h ∧ k'+h < k+h') :
    potential (base lam τ) d k' h' ≤ forecast f U (base lam τ) d k h j := by
  unfold forecast outcome
  split
  · rename_i hj
    split
    · rename_i hy
      rw [(hp hy).1,(hp hy).2]
    rename_i hy
    have hz : j ∈ clean f U := by_contra fun hn => hy (mem_sdiff.mpr ⟨hj,hn⟩)
    rw [(hc hz).1,(hc hz).2]
  rename_i hj
  obtain ⟨h₀,h₁,h₂,_⟩ := hq hj
  exact collision_le hb.base_range.1 hb.base_range.2 _ hh (by omega) h₁.le h₂

end Short
end CliqueSubdivisions
