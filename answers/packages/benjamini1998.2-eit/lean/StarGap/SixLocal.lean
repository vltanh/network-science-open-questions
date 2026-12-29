module

public import StarGap.Pairs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V : Type}

theorem pair_total (U : Finset V) (P : Finset V → Prop) (hp : increasing P) :
    (↑(#U-2) : ℝ) * #(goodPairs U P) =
      ∑ F ∈ triples U P, (multiplicity U P F : ℝ) := by
  have he := gather U (fun _ => 1) P hp
  have hf (e) (he' : e ∈ goodPairs U P) :
      ∑ _ ∈ fan U e, (1:ℝ) = ↑(#U-2) := by
    obtain ⟨ha,hb⟩ := mem_powersetCard.mp (mem_filter.mp he').1
    simp [fan_size U e ha hb]
  rw [sum_congr rfl hf, sum_const, nsmul_eq_mul, mul_comm] at he
  simpa only [mul_one,triples] using he

theorem marked_bound (U : Finset V) (P : Finset V → Prop)
    (hp : increasing P) (hn : ¬ P ∅)
    (he : ∀ F ∈ U.powerset, ¬ P ∅ → P F → ∃ e ∈ goodPairs U P, e ⊆ F) :
    markedCount U P ≤ 2*((↑(#U-2) : ℝ) * #(goodPairs U P) - #(triples U P)) := by
  rw [markedCount,ite_eq_right hn,gather _ _ _ hp,pair_total _ _ hp]
  have hh : (#(triples U P) : ℝ) = ∑ _ ∈ triples U P, (1:ℝ) := by simp
  rw [hh,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun F hF => ?_
  obtain ⟨hf,hp'⟩ := mem_filter.mp hF
  obtain ⟨e,he',hes⟩ := he F (mem_powerset.mpr (mem_powersetCard.mp hf).1) hn hp'
  have hm : 0 < multiplicity U P F := card_pos.mpr ⟨e,mem_filter.mpr ⟨he',hes⟩⟩
  by_cases ht : 2 ≤ multiplicity U P F
  · have : 2 ≤ (multiplicity U P F : ℝ) := by exact_mod_cast ht
    rw [hit_true ht]
    linarith
  · simp [show multiplicity U P F = 1 by omega]

theorem marked_nonnegative (U : Finset V) (P : Finset V → Prop) :
    0 ≤ markedCount U P := by
  unfold markedCount
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_nonneg _

theorem sixDelta (U : Finset V) (P : Finset V → Prop) (hu : #U = 6)
    (hp : increasing P)
    (he : ∀ F ∈ U.powerset, ¬ P ∅ → P F → ∃ e ∈ goodPairs U P, e ⊆ F)
    (t ε : ℝ) (ht : 0 < t) (ht' : t < 1) (hε : 0 ≤ ε) :
    eventMass U.powerset (tilted U t (fun _ => ε)) P - eventMass U.powerset (atom U t) P ≤
      t^3 * (1-t)^3 * (4*(1+4*(t/(1-t))) * ε^2 * pairCount U P - ε * markedCount U P) := by
  by_cases hn : P ∅
  · have hf (S : Finset V) := hit_true (hp (empty_subset S) hn)
    simp [eventMass,hf,pairCount,markedCount,hn,atom_normal,tilted_normal]
  have hm : 3 ≤ #U := by omega
  have hf (e) (he' : e ∈ goodPairs U P) :
      ∑ _ ∈ fan U e, ε = 4*ε := by
    obtain ⟨ha,hb⟩ := mem_powersetCard.mp (mem_filter.mp he').1
    norm_num [fan_size U e ha hb,hu]
  rw [expand_delta _ _ _ _ hn,linear_shift _ _ _ hm ht',
    quadratic_shift _ _ _ hm ht',sum_congr rfl hf,
    sum_congr rfl (fun e (hh : e ∈ goodPairs U P) => congrArg (· ^ 2) (hf e hh))]
  have h := marked_bound U P hp hn he
  norm_num [hu] at h
  have hsz : (#(triples U P) : ℝ) ≤ 4 * #(goodPairs U P) := by
    linarith only [h,marked_nonnegative U P]
  simp only [hu, show 6-3 = 3 from rfl, sum_const,nsmul_eq_mul,pairCount,ite_eq_right hn,
    ← show triples U P = (U.powersetCard 3).filter P from rfl]
  have ha : 0 ≤ t^3 * (1-t)^3 := mul_nonneg (by positivity) (pow_nonneg (sub_pos.mpr ht').le _)
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha hε),
    mul_le_mul_of_nonneg_left hsz (mul_nonneg ha (sq_nonneg ε))]

theorem sixPairShift (U e : Finset V) (hu : #U = 6) (he : e ⊆ U) (he' : #e = 2)
    (t ε : ℝ) : shift U t (fun _ => ε) e = -4 * (t / (1-t)) * ε := by
  norm_num [shift, he',fan_size U e he he',hu]
  ring

theorem pair_fan_six (U : Finset V) (hu : #U = 6)
    (P : Finset V → Prop) (ε : ℝ) (e) (he' : e ∈ goodPairs U P) :
    ∑ _ ∈ fan U e, ε = 4*ε := by
  obtain ⟨ha,hb⟩ := mem_powersetCard.mp (mem_filter.mp he').1
  norm_num [fan_size U e ha hb,hu]

theorem emptySix (U : Finset V) (hu : #U = 6)
    (t ε : ℝ) (ht : t < 1) :
    tilted U t (fun _ => ε) ∅ = atom U t ∅ *
      (1+(t/(1-t))^3*(80*ε-(240*(t/(1-t))+20)*ε^2)) := by
  have hs : ∑ F ∈ U.powerset, atom U t F * (1+shift U t (fun _ => ε) F)^2 =
      1 + 2 * (∑ F ∈ U.powerset, atom U t F * hit True * shift U t (fun _ => ε) F) +
      ∑ F ∈ U.powerset, atom U t F * hit True * (shift U t (fun _ => ε) F)^2 := by
    rw [← atom_normal U t, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [hit_true trivial,atom_normal]
    ring
  let P : Finset V → Prop := fun _ => True
  have he := pair_fan_six U hu P ε
  have hlin := linear_shift U t (fun _ => ε) (by omega) ht P
  have hquad := quadratic_shift U t (fun _ => ε) (by omega) ht P
  change (∑ F ∈ U.powerset, atom U t F * (1+shift U t (fun _ => ε) F)^2) =
      1 + 2 * (∑ F ∈ U.powerset, atom U t F * hit (P F) * shift U t (fun _ => ε) F) +
      ∑ F ∈ U.powerset, atom U t F * hit (P F) * (shift U t (fun _ => ε) F)^2 at hs
  rw [hlin,hquad,sum_congr rfl he,
    sum_congr rfl (fun e (hh : e ∈ goodPairs U P) =>
      congrArg (· ^ 2) (he e hh))] at hs
  rw [tilted,ite_eq_left rfl,hs]
  norm_num [shift,goodPairs,P,atom,hu,card_powersetCard,Nat.choose]
  have := sub_pos.mpr ht
  field_simp
  ring

def upperRatio (t : ℝ) : ℝ := if t ≤ 3/10 then 21/20 else 11/8

theorem ratioBounds (t : ℝ) :
    0 < patchRatio t ∧ patchRatio t ≤ 1 ∧
    1 ≤ upperRatio t ∧ (1+1/250)^2 ≤ upperRatio t ∧ patchRatio t * upperRatio t ≤ 77/80 := by
  unfold patchRatio upperRatio
  split_ifs <;> norm_num

theorem lambda_le (t : ℝ) (ht : t ≤ 51/100) :
    t/(1-t) ≤ 21/20 := (div_le_iff₀ (by linarith : 0 < 1-t)).mpr (by linarith)

theorem empty_ratio (t : ℝ) (ht : 0 < t) (ht' : t ≤ 51/100) :
    let q := t/(1-t)
    1 ≤ 1+q^3*(80*(1/250)-(240*q+20)*(1/250)^2) ∧
    1+q^3*(80*(1/250)-(240*q+20)*(1/250)^2) ≤ upperRatio t := by
  intro q
  have hq : 0 ≤ q := div_nonneg ht.le (by linarith)
  have hu : q ≤ 21/20 := lambda_le t ht'
  have hs : 80*(1/250)-(240*q+20)*(1/250)^2 ≤ 8/25 := by linarith
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))
  · refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (pow_nonneg hq 3))) ?_
    unfold upperRatio
    split_ifs with h
    · have hq' : q ≤ 3/7 :=
        (div_le_iff₀ (by linarith : 0 < 1-t)).mpr (by linarith)
      linarith only [pow_le_pow_left₀ hq hq' 3]
    · linarith only [pow_le_pow_left₀ hq hu 3]

theorem six_ratio (U : Finset V) (hu : #U = 6) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 51/100)
    (S : Finset V) (hs : S ∈ U.powerset) :
    0 < 1 + shift U t (fun _ => 1/250) S ∧
    patchRatio t * upperRatio t * atom U t S ≤ tilted U t (fun _ => 1/250) S ∧
    tilted U t (fun _ => 1/250) S ≤ upperRatio t * atom U t S := by
  have hp : t < 1 := by linarith
  have hw := atom_nonneg U S ht.le hp.le
  obtain ⟨_,_,hl,hu',hc⟩ := ratioBounds t
  by_cases he : S = ∅
  · subst S
    obtain ⟨h1,h2⟩ := empty_ratio t ht ht'
    rw [emptySix U hu _ _ hp]
    refine ⟨by simp [shift],?_,?_⟩
    · rw [mul_comm _ (atom U t ∅)]
      exact mul_le_mul_of_nonneg_left (le_trans hc (by linarith only [h1])) hw
    · rw [mul_comm (upperRatio t)]
      exact mul_le_mul_of_nonneg_left h2 hw
  rw [tilted,ite_eq_right he,add_zero,mul_comm (atom U t S)]
  have h : 0 < 1 + shift U t (fun _ => 1/250) S ∧
      77/80 ≤ (1 + shift U t (fun _ => 1/250) S)^2 ∧
      (1 + shift U t (fun _ => 1/250) S)^2 ≤ (1+1/250)^2 := by
    by_cases h2 : #S = 2
    · rw [sixPairShift _ _ hu (mem_powerset.mp hs) h2]
      have hl' := lambda_le t ht'
      have hq : 0 ≤ t/(1-t) := div_nonneg ht.le (sub_pos.mpr hp).le
      have h0 : 1229 / 1250 ≤ 1 + -4 * (t/(1-t)) * (1/250) := by linarith
      exact ⟨by linarith, le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1229/1250) h0 2),
        pow_le_pow_left₀ (by linarith) (by linarith) 2⟩
    · by_cases h3 : #S = 3 <;> norm_num [shift,h2,h3]
  exact ⟨h.1, mul_le_mul_of_nonneg_right (hc.trans h.2.1) hw,
    mul_le_mul_of_nonneg_right (h.2.2.trans hu') hw⟩

/-- Positivity in the Bernstein basis on [1/5,51/100]. -/
theorem cubeFactor (t : ℝ) (ht : 1/5 ≤ t) (ht' : t ≤ 51/100) :
    1/50 ≤ t^2*(1-t)^3 := by
  let u := 51-100*t
  let v := 100*t-20
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  rw [← sub_nonneg]
  have h : t^2*(1-t)^3-1/50 =
      (4800000*u^5 + 420800000*u^4*v + 1481440000*u^3*v^2 + 1669610000*u^2*v^3 +
       738804200*u*v^4 + 106005049*v^5)/(31^5 * 10^10) := by unfold u v; ring
  rw [h]
  positivity

theorem savedFactor (r t : ℝ) (hr : 1/5-stepGap ≤ r) (hrt : t-r = 2*stepGap)
    (ht : t ≤ 51/100) :
    1/20 ≤ 3*patchRatio t*r^2-4*(1+4*(t/(1-t)))*(1/250) := by
  unfold stepGap at hr hrt
  unfold patchRatio
  split_ifs with h
  · have hq : t/(1-t) ≤ 3/7 := (div_le_iff₀ (by linarith : 0 < 1-t)).mpr (by linarith)
    have hr' : 199/1000 ≤ r := by linarith
    linarith only [hq,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 199/1000) hr' 2]
  · have hr' : 299/1000 ≤ r := by linarith
    linarith only [lambda_le t ht,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 299/1000) hr' 2]

theorem sixArithmetic (r t : ℝ) (hr : 1/5-stepGap ≤ r) (hrt : t-r = 2*stepGap)
    (ht : 1/5 ≤ t) (ht' : t ≤ 51/100) (M J : ℝ) (hm : 0 ≤ M)
    (hj : 3*patchRatio t*r^2*M ≤ J) :
    t^3*(1-t)^3 * (4*(1+4*(t/(1-t))) * (1/250)^2*M - (1/250)*J) +
      2*t*(t-r)*M ≤ 0 := by
  have hf := cubeFactor t ht ht'
  have hg := savedFactor r t hr hrt ht'
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 0 ≤ 1-t := by linarith
  have h := mul_le_mul hf hg (by norm_num) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ t*(1/250)*M by positivity)
  have h2 := mul_le_mul_of_nonneg_left hj (show 0 ≤ t^3*(1-t)^3*(1/250) by positivity)
  rw [hrt,stepGap]
  linarith only [h1,h2]

end StarGap
