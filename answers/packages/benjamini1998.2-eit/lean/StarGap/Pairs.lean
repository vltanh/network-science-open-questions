module

public import StarGap.Quantitative

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V : Type}

/-- Sampling a product at t and independently retaining a fraction r/t
of its open ports gives the product at r. -/
theorem thinAtom (U T : Finset V) (hT : T ⊆ U) (r t : ℝ) (ht : 0 < t) :
    ∑ S ∈ U.powerset, atom U t S * (atom S (r/t) T * hit (T ⊆ S)) =
      atom U r T := by
  have hsplit (S : Finset V) (hS : S ⊆ U) (h : T ⊆ S) :
      atom U t S * (atom S (r/t) T * hit (T ⊆ S)) =
      r^#T * ((t-r)^#(S\T) * (1-t)^#((U\T)\(S\T))) := by
    have hc := card_le_card h
    have hc' := card_le_card hS
    have hd : (U\T)\(S\T) = U\S := by
      ext v
      simp only [mem_sdiff]
      exact ⟨fun hs => ⟨hs.1.1,fun hv => hs.2 ⟨hv,hs.1.2⟩⟩,
        fun hs => ⟨⟨hs.1,fun hv => hs.2 (h hv)⟩,fun h' => hs.2 h'.1⟩⟩
    rw [hit_true h, mul_one, hd, card_sdiff_of_subset hS, card_sdiff_of_subset h,
      atom, atom, show t^#S = t^#T * t^(#S-#T) by rw [← pow_add,Nat.add_sub_of_le hc]]
    rw [show 1-r/t = (t-r)/t by field_simp, div_pow, div_pow]
    field_simp
  calc
    _ = ∑ S ∈ U.powerset.filter (T ⊆ ·), atom U t S * (atom S (r/t) T * hit (T ⊆ S)) :=
      (sum_subset (filter_subset _ _) fun S hs hno => by
        rw [hit_false fun h => hno (mem_filter.mpr ⟨hs,h⟩)]
        ring).symm
    _ = ∑ A ∈ (U\T).powerset, r^#T * ((t-r)^#A * (1-t)^#((U\T)\A)) := by
      apply sum_bij (fun S _ => S\T)
      · intro S h
        exact mem_powerset.mpr (sdiff_subset_sdiff
          (mem_powerset.mp (mem_filter.mp h).1) Subset.rfl)
      · intro A hA B hB he
        rw [← sdiff_union_of_subset (mem_filter.mp hA).2,he,
          sdiff_union_of_subset (mem_filter.mp hB).2]
      · intro A hA
        have ha := mem_powerset.mp hA
        have hd : Disjoint T A := disjoint_left.mpr
          fun v ht' hv => (mem_sdiff.mp (ha hv)).2 ht'
        exact ⟨T ∪ A,mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset hT (ha.trans sdiff_subset)),subset_union_left⟩,
          union_sdiff_cancel_left hd⟩
      · exact fun S hS => hsplit _ (mem_powerset.mp (mem_filter.mp hS).1) (mem_filter.mp hS).2
    _ = _ := by
      rw [← mul_sum]
      have h := prod_add (fun _ : V => t-r) (fun _ => 1-t) (U\T)
      simp only [prod_const, show t-r+(1-t) = 1-r by ring] at h
      rw [← h, card_sdiff_of_subset hT, atom]

theorem thinEvent (U : Finset V) (P : Finset V → Prop) (r t : ℝ) (ht : 0 < t) :
    eventMass U.powerset (atom U r) P =
      ∑ S ∈ U.powerset, atom U t S * eventMass S.powerset (atom S (r/t)) P := by
  calc
    _ = ∑ T ∈ U.powerset, ∑ S ∈ U.powerset,
      atom U t S * (atom S (r/t) T * hit (T ⊆ S)) * hit (P T) := by
      refine sum_congr rfl fun T hT => ?_
      rw [← sum_mul, thinAtom U T (mem_powerset.mp hT) r t ht]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun S hS => ?_
      rw [← sum_subset (powerset_mono.mpr (mem_powerset.mp hS)) (fun T _ hn => by
        rw [hit_false fun h => hn (mem_powerset.mpr h)]
        ring)]
      rw [eventMass, mul_sum]
      refine sum_congr rfl fun T hT => ?_
      rw [hit_true (mem_powerset.mp hT)]
      ring

theorem eventBound (U : Finset V) (P : Finset V → Prop)
    (he : ∀ F ∈ U.powerset, P F → ∃ e ∈ goodPairs U P, e ⊆ F)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    eventMass U.powerset (atom U t) P ≤ t^2 * #(goodPairs U P) := by
  calc
    _ ≤ ∑ S ∈ U.powerset, atom U t S * ∑ e ∈ goodPairs U P, hit (e ⊆ S) := by
      refine sum_le_sum fun S hs => mul_le_mul_of_nonneg_left ?_ (atom_nonneg _ _ ht.le ht'.le)
      by_cases hh : P S
      · obtain ⟨e,he',hes⟩ := he S hs hh
        refine le_trans ?_ (single_le_sum (f := fun e => hit (e ⊆ S))
          (fun _ _ => hit_nonneg _) he')
        rw [hit_true hh,hit_true hes]
      · rw [hit_false hh]
        exact sum_nonneg fun _ _ => hit_nonneg _
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      have h (e) (he' : e ∈ goodPairs U P) :
          ∑ S ∈ U.powerset, atom U t S * hit (e ⊆ S) = t^2 := by
        obtain ⟨ha,hb⟩ := mem_powersetCard.mp (mem_filter.mp he').1
        rw [atomCylinder U e t ha,hb]
      rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_comm]

/-- Thinning the t-product law to the r-product law bounds the cost of an
increase in the independent parameter when pairs witness the event. See `lem:delta`. -/
theorem pairIncrease {V : Type} (U : Finset V) (P : Finset V → Prop)
    (hp : increasing P)
    (he : ∀ F ∈ U.powerset, ¬ P ∅ → P F → ∃ e ∈ goodPairs U P, e ⊆ F)
    (r t : ℝ) (hr : 0 < r) (hrt : r ≤ t) (ht : t < 1) :
    eventMass U.powerset (atom U t) P - eventMass U.powerset (atom U r) P ≤
      2 * t * (t-r) * pairCount U P := by
  have ht0 := hr.trans_le hrt
  by_cases hn : P ∅
  · have hf (S : Finset V) := hit_true (hp (empty_subset S) hn)
    simp [eventMass,hf,pairCount,hn,atom_normal]
  have hb := eventBound U P (fun F hF => he F hF hn) t ht0 ht
  have hlo : (r/t)^2 * eventMass U.powerset (atom U t) P ≤
      eventMass U.powerset (atom U r) P := by
    rw [thinEvent U P r t ht0,eventMass,mul_sum]
    refine sum_le_sum fun S hS => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (atom_nonneg _ _ ht0.le ht.le)
    have hw (T : Finset V) :=
      atom_nonneg S T (show 0 ≤ r/t by positivity) ((div_le_one ht0).mpr hrt)
    by_cases hh : P S
    · obtain ⟨e,he',hes⟩ := he S hS hn hh
      rw [hit_true hh,mul_one,← (mem_powersetCard.mp (mem_filter.mp he').1).2,
        ← atomCylinder S e _ hes]
      exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
        (hit_mono (fun h => hp h (mem_filter.mp he').2)) (hw T)
    · rw [hit_false hh,mul_zero]
      exact sum_nonneg fun T _ => mul_nonneg (hw T) (hit_nonneg _)
  rw [pairCount,ite_eq_right hn]
  have hsq := pow_le_one₀ (show 0 ≤ r/t by positivity) ((div_le_one ht0).mpr hrt) (n := 2)
  have hp' := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hsq)
  have hmul : (r/t)^2*t^2 = r^2 := by field_simp
  linarith only [hlo, hp', congrArg (fun x => x * (#(goodPairs U P) : ℝ)) hmul,
    mul_nonneg (sq_nonneg (t-r)) (Nat.cast_nonneg (α := ℝ) #(goodPairs U P))]

theorem delete_atom (U S T : Finset V) (hS : S ⊆ T) (hT : T ⊆ U)
    (r : ℝ) (hr : 0 < r) :
    atom U r S = atom U r T * ((1-r)/r)^#(T\S) := by
  have h1 := card_le_card hS
  have h2 := card_le_card hT
  rw [atom,atom,card_sdiff_of_subset hS,div_pow,
    show #U-#S = #U-#T+(#T-#S) by omega,pow_add (1-r),
    show r^#T = r^#S * r^(#T-#S) by rw [← pow_add,Nat.add_sub_of_le h1]]
  field_simp

/-- Bound the probability cost of forcing at most two prescribed ports. See `eq:ordered`. -/
theorem localRepair {V : Type} (U H : Finset V) (hH : #H ≤ 2)
    (w : Finset V → ℝ) (r c L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hc : 0 < c) (hl : 0 < L)
    (hw : ∀ S ∈ U.powerset, c * L * atom U r S ≤ w S ∧ w S ≤ L * atom U r S)
    (A Z : Finset V → Prop)
    (ha : ∀ S ∈ U.powerset, A S → ∃ T ∈ U.powerset, Z T ∧ S ⊆ T ∧ T ⊆ S ∪ H) :
    c * r^2 * eventMass U.powerset w A ≤ eventMass U.powerset w Z := by
  let d := (1-r)/r
  have hd : 0 ≤ d := div_nonneg (sub_pos.mpr hr').le hr.le
  let R := fun S T M : Finset V => if S = T\M then w T * hit (Z T) * d^#M else 0
  have hn (T) (ht : T ∈ U.powerset) : 0 ≤ w T :=
    (mul_nonneg (mul_nonneg hc.le hl.le) (atom_nonneg _ _ hr.le hr'.le)).trans (hw T ht).1
  have hR (S T) (ht : T ∈ U.powerset) (M) : 0 ≤ R S T M := by
    have := hn _ ht
    have := hit_nonneg (Z T)
    unfold R
    split_ifs <;> positivity
  have hs (S : Finset V) (hS : S ∈ U.powerset) :
      c * (w S * hit (A S)) ≤ ∑ T ∈ U.powerset, ∑ M ∈ H.powerset, R S T M := by
    by_cases h : A S
    · obtain ⟨T,ht,hz,hst,hth⟩ := ha _ hS h
      have hm : T\S ∈ H.powerset := by
        apply mem_powerset.mpr
        intro v hv
        exact (mem_union.mp (hth (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
      refine le_trans ?_ (single_le_sum
        (f := fun T => ∑ M ∈ H.powerset, R S T M)
        (fun _ ht' => sum_nonneg (fun _ _ => hR _ _ ht' _)) ht)
      refine le_trans ?_ (single_le_sum (f := R S T) (fun _ _ => hR _ _ ht _) hm)
      have he : S = T\(T\S) := by
        ext v
        simp only [mem_sdiff]
        exact ⟨fun hv => ⟨hst hv,fun h' => h'.2 hv⟩,
          fun hv => by_contra fun hn' => hv.2 ⟨hv.1,hn'⟩⟩
      unfold R
      rw [hit_true h,mul_one,ite_eq_left he,hit_true hz,mul_one]
      refine le_trans (mul_le_mul_of_nonneg_left (hw S hS).2 hc.le) ?_
      rw [delete_atom U S T hst (mem_powerset.mp ht) _ hr,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw T ht).1 (pow_nonneg hd _)
    · rw [hit_false h,mul_zero,mul_zero]
      exact sum_nonneg fun _ ht => sum_nonneg fun _ _ => hR _ _ ht _
  have he (T) (ht : T ∈ U.powerset) :
      (∑ S ∈ U.powerset, ∑ M ∈ H.powerset, R S T M) = w T * hit (Z T) * (r⁻¹)^#H := by
    rw [sum_comm]
    have hsum (M : Finset V) : ∑ S ∈ U.powerset, R S T M = w T * hit (Z T) * d^#M := by
      have hm := mem_powerset.mpr (show T\M ⊆ U from sdiff_subset.trans (mem_powerset.mp ht))
      simp [R,hm]
    rw [sum_congr rfl (fun M (_ : M ∈ H.powerset) => hsum M), ← mul_sum]
    have h := prod_one_add (f := fun _ : V => d) H
    simp only [prod_const,show 1+d = r⁻¹ from by unfold d; field_simp; ring] at h
    rw [h]
  have hmass := sum_le_sum hs
  rw [← mul_sum, sum_comm (s := U.powerset) (f := fun S T => ∑ M ∈ H.powerset, R S T M),
    sum_congr rfl he,← sum_mul] at hmass
  have hi : (r⁻¹)^#H ≤ (r⁻¹)^2 := pow_le_pow_right₀ ((one_le_inv₀ hr).mpr hr'.le) hH
  rw [mul_comm c, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hmass (sq_nonneg r)) ?_
  have h0 : 0 ≤ eventMass U.powerset w Z := sum_nonneg fun T ht =>
    mul_nonneg (hn T ht) (hit_nonneg _)
  change r^2 * (eventMass U.powerset w Z * (r⁻¹)^#H) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi h0) (sq_nonneg r)) ?_
  exact le_of_eq (by field_simp)

end StarGap
