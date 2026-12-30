module

public import FiberBound.TransferGain
public import FiberBound.Excess

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open Real MeasureTheory

/-- Proposition 11 `prop:isolatedBound`.
Independent marks reassign isolated vertices and yield a quantitative gain. -/
theorem isolatedBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) (u : ℝ) (hu : 0 ≤ u) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) +
      Real.exp (-u) * (1-S.card*Real.exp (-u*(1-t/S.card))) / 4 ≤ b := by
  obtain ⟨K,hK,h⟩ := ht
  have ht : t ≤ S.card := he.score_le ⟨K,hK,h⟩
  have hn : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hK
  have hd : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have ht' : 0 ≤ t := by rw [h]; unfold induced; positivity
  obtain ⟨s,hs'⟩ := hs
  obtain ⟨b,hb,hb'⟩ := regroup_law he hs' hK (exp (-u/K.card))
  refine ⟨b,hb,?_⟩
  let x (v : G) := overlap e K v / K.card
  have hx (v : G) (_ : v ∈ S) : 0 ≤ x v := by unfold x overlap; positivity
  have hx' (v : G) (_ : v ∈ S) : x v ≤ 1 := (div_le_one hn).mpr (overlap_le _ _ _)
  have hm : ∑ v ∈ S, x v = S.card*(t/S.card) := by
    unfold x
    rw [←sum_div,sum_overlap e he,←h,mul_div_cancel₀ _ hd.ne']
  have hj : S.card * t / (2*S.card-t) = S.card * jac (t/S.card) := by
    unfold jac
    rw [show 2-t/S.card = (2*S.card-t)/S.card by field_simp,
      div_div_div_cancel_right₀ hd.ne',mul_div_assoc]
  rw [hj]
  refine (adjusted_sum S x u _ hu hx hx' (div_nonneg ht' hd.le) ((div_le_one hd).mpr ht)
    hm).trans ((add_le_add ?_ (div_le_div_of_nonneg_right (quietRoot_bound e hK S u hu)
      (by norm_num))).trans hb')
  have hi (v : G) (_ : v ∈ S) :
      Integrable (fun ω => if e v ∈ sample e K ω (e 1) then (1:ℝ) else 0)
        (priorities G) :=
    (sample_readable e hK).int (e 1) (fun F => if e v ∈ F then 1 else 0)
      1 (fun _ => by split <;> simp)
  simp_rw [he.degree, one_mul]
  rw [integral_finsetSum S hi]
  refine sum_le_sum fun v _ => ?_
  unfold jac x
  rw [show 2-overlap e K v/K.card = (2*K.card-overlap e K v)/K.card by field_simp,
    div_div_div_cancel_right₀ hn.ne']
  exact retained e hK v

/-- Theorem C `thm:strictBound`.
The lower curve and discrepancy bound are strict at each nonamenable graph. -/
theorem strictBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (lawScores R e) b)
    (had : a < S.card) :
    S.card * a / (2*S.card-a) + Real.exp (-Real.log (2*S.card) / (1-a/S.card)) / 8 ≤ b ∧
      S.card * a / (2*S.card-a) < b ∧ a-b < (3-2*Real.sqrt 2)*S.card := by
  have hd : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hp : 0 < 1-a/S.card := sub_pos.mpr ((div_lt_one hd).mpr had)
  let u := Real.log (2*S.card) / (1-a/S.card)
  have hl : 1 ≤ 2*(S.card:ℝ) := by
    have h : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
    linarith
  have hu : 0 ≤ u := div_nonneg (log_nonneg hl) hp.le
  let c := b - exp (-u)/8
  have lower (t : ℝ) (ht : t ∈ finiteScores R) : S.card*t/(2*S.card-t) ≤ c := by
    obtain ⟨v,hv,h⟩ := isolatedBound R e S he hs t ht u hu
    have h₁ : exp (-u*(1-t/S.card)) ≤ 1/(2*S.card) := by
      have hv : -u*(1-t/S.card) ≤ -u*(1-a/S.card) :=
        mul_le_mul_of_nonpos_left (sub_le_sub_left (div_le_div_of_nonneg_right
          (ha.1 ht) hd.le) _) (neg_nonpos.mpr hu)
      refine (exp_le_exp.mpr hv).trans_eq ?_
      rw [neg_mul,exp_neg]
      unfold u
      rw [div_mul_cancel₀ _ hp.ne',exp_log (by positivity),one_div]
    have h₂ : (S.card:ℝ)*exp (-u*(1-t/S.card)) ≤ 1/2 := by
      refine (mul_le_mul_of_nonneg_left h₁ hd.le).trans_eq ?_
      field_simp
    have h₃ := mul_le_mul_of_nonneg_left h₂ (exp_pos (-u)).le
    unfold c
    linarith only [h₃,h,hb.1 hv]
  obtain ⟨t,ht,ht'⟩ := he.positive_score hs
  have ha' := ht'.trans_le (ha.1 ht)
  have hc : 0 < c := (div_pos (mul_pos hd ht') (by linarith [he.score_le ht])).trans_le
    (lower t ht)
  have hr : a ≤ 2*S.card*c / (S.card+c) := by
    apply ha.2
    intro x hx
    have h := (div_le_iff₀ (by linarith [he.score_le hx])).mp (lower x hx)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hm : S.card * a / (2*S.card-a) ≤ c := by
    rw [div_le_iff₀ (by linarith)]
    rw [le_div_iff₀ (by positivity)] at hr
    nlinarith
  have hcb : c < b := sub_lt_self _ (div_pos (exp_pos _) (by norm_num))
  refine ⟨?_,hm.trans_lt hcb,?_⟩
  · rw [neg_div]
    exact (le_sub_iff_add_le.mp hm)
  · exact (sub_lt_sub_left hcb a).trans_le (discrepancy a c _ ha' had.le hm).2

end FiberBound
