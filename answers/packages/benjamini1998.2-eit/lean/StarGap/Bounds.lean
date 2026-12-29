module

public import StarGap.Product
public import StarGap.Compare

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

/-- A uniform choice of the perturbation size, atom margin and comparison prices. -/
structure Control (D : ℕ) (r t b ε η : ℝ) : Prop where
  size : 3 ≤ D
  margin : 0 < b
  lower : b ≤ r
  order : r ≤ t
  upper : b ≤ 1 - t
  tilt : 0 < ε
  triple : ε ≤ η
  pair : (D : ℝ) * ε ≤ b * η
  small : 4 * η ≤ b^D
  price : (D : ℝ)^2 * (D * 2^D * (t-r) + η^2) ≤ b^D / 4 * (2 * b^D * ε)

namespace Control

variable {V B : Type} {D : ℕ} {r t b ε η : ℝ}

theorem rt (p : Control D r t b ε η) : 0 < r ∧ 0 < t ∧ r < 1 ∧ t < 1 :=
  ⟨p.margin.trans_le p.lower, p.margin.trans_le (p.lower.trans p.order),
    p.order.trans_lt (by linarith [p.upper, p.margin]), by linarith [p.upper, p.margin]⟩

theorem bsmall (p : Control D r t b ε η) : b ≤ 1 := p.lower.trans p.rt.2.2.1.le

theorem ηsmall (p : Control D r t b ε η) : η ≤ 1 / 4 := by
  linarith [p.small, pow_le_one₀ (n := D) p.margin.le p.bsmall]

theorem κpos (p : Control D r t b ε η) : 0 < b^D / 4 :=
  div_pos (pow_pos p.margin _) (by norm_num)

theorem εpos (p : Control D r t b ε η) : 0 < η := p.tilt.trans_le p.triple

theorem mass_lower (p : Control D r t b ε η) {u : ℝ} (hu : r ≤ u) (hu' : u ≤ t)
    {m k : ℕ} (hm : m ≤ D) (hk : k ≤ m) :
    b^D ≤ u^k * (1-u)^(m-k) := by
  apply (pow_le_pow_of_le_one p.margin.le p.bsmall hm).trans
  calc
    _ = b^k * b^(m-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    _ ≤ _ := by
      have hbu := p.lower.trans hu
      exact mul_le_mul (pow_le_pow_left₀ p.margin.le hbu _)
        (pow_le_pow_left₀ p.margin.le (p.upper.trans (sub_le_sub_left hu' _)) _)
        (pow_nonneg p.margin.le _) (pow_nonneg (p.margin.le.trans hbu) _)

theorem shift_small (p : Control D r t b ε η) {U S : Finset V}
    (hU : #U ≤ D) (hS : S ∈ U.powerset) :
    -η ≤ shift U t (fun _ => ε) S ∧ shift U t (fun _ => ε) S ≤ η := by
  have hep := p.εpos
  have he := p.tilt
  have htt := p.rt.2.1
  have h1 := sub_pos.mpr p.rt.2.2.2
  by_cases hp : #S = 2
  · rw [shift, ite_eq_right (by omega : #S ≠ 3), ite_eq_left hp, zero_sub, sum_const,
      nsmul_eq_mul, fan_size U S (mem_powerset.mp hS) hp]
    have hh : (↑(#U - 2) : ℝ) * ε ≤ (1-t)*η := by
      apply le_trans _ (p.pair.trans (mul_le_mul_of_nonneg_right p.upper hep.le))
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) he.le
    constructor
    · rw [neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ h1, mul_comm η]
      exact (mul_le_of_le_one_left (by positivity) p.rt.2.2.2.le).trans hh
    · exact (neg_nonpos.mpr (by positivity)).trans hep.le
  · rw [shift, ite_eq_right hp, sub_zero]
    split
    · exact ⟨by linarith, p.triple⟩
    · exact ⟨by linarith, hep.le⟩

theorem shift_positive (p : Control D r t b ε η) {U S : Finset V}
    (hU : #U ≤ D) (hS : S ∈ U.powerset) :
    0 < 1 + shift U t (fun _ => ε) S := by
  linarith [(p.shift_small hU hS).1, p.ηsmall]

theorem atom_lower (p : Control D r t b ε η) {U S : Finset V}
    (hU : #U ≤ D) (hS : S ∈ U.powerset) :
    b^D / 4 ≤ atom U r S := by
  have h := p.mass_lower le_rfl p.order hU (card_le_card (mem_powerset.mp hS))
  unfold atom
  linarith [p.κpos]

theorem tilted_lower (p : Control D r t b ε η) {U S : Finset V}
    (hU : #U ≤ D) (hS : S ∈ U.powerset) :
    b^D / 4 ≤ tilted U t (fun _ => ε) S := by
  have hbase : b^D ≤ atom U t S :=
    p.mass_lower p.order le_rfl hU (card_le_card (mem_powerset.mp hS))
  have hnn := p.κpos
  have hep := p.εpos
  rw [tilted]
  by_cases h0 : S = ∅
  · have hempty : shift U t (fun _ => ε) S = 0 := by simp [shift, h0]
    rw [ite_eq_left h0, hempty, add_zero, one_pow, mul_one]
    have htotal :
        (∑ T ∈ U.powerset, atom U t T * (1 + shift U t (fun _ => ε) T)^2) ≤ 1 + 3*η := by
      calc
        _ ≤ ∑ T ∈ U.powerset, atom U t T * (1 + 3*η) := by
          refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_
            (atom_nonneg _ _ p.rt.2.1.le p.rt.2.2.2.le)
          have hsf := p.shift_small hU hT
          apply le_trans (pow_le_pow_left₀ (p.shift_positive hU hT).le
            (add_le_add_right hsf.2 1) 2)
          nlinarith [p.ηsmall]
        _ = _ := by rw [← sum_mul, atom_normal, one_mul]
    linarith only [htotal, p.small, hbase]
  · rw [ite_eq_right h0, add_zero]
    have hpow : 1/4 ≤ (1 + shift U t (fun _ => ε) S)^2 := by
      have hhalf : (1:ℝ)/2 ≤ 1 + shift U t (fun _ => ε) S := by
        linarith [p.ηsmall, (p.shift_small hU hS).1]
      nlinarith
    rw [div_eq_mul_one_div]
    exact mul_le_mul hbase hpow (by norm_num) (atom_nonneg _ _ p.rt.2.1.le p.rt.2.2.2.le)

theorem quadratic_bound (p : Control D r t b ε η) {U : Finset V}
    (hU : #U ≤ D) (P : Finset V → Prop) :
    (∑ S ∈ U.powerset, atom U t S * hit (P S) * (shift U t (fun _ => ε) S)^2) ≤ η^2 := by
  calc
    _ ≤ ∑ S ∈ U.powerset, atom U t S * η^2 := by
      refine sum_le_sum fun S hS => ?_
      have hnn := atom_nonneg U S p.rt.2.1.le p.rt.2.2.2.le
      obtain ⟨hlo, hhi⟩ := p.shift_small hU hS
      exact mul_le_mul (mul_le_of_le_one_right hnn (hit_le_one _))
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)])
        (sq_nonneg _) hnn
    _ = _ := by rw [← sum_mul, atom_normal, one_mul]

theorem independent_increase (p : Control D r t b ε η) {U : Finset V}
    (hU : #U ≤ D) (P : Finset V → Prop) :
    eventMass U.powerset (atom U t) P - eventMass U.powerset (atom U r) P ≤
      (D : ℝ) * 2^D * (t-r) := by
  have hnn := sub_nonneg.mpr p.order
  have hd := p.rt.1
  unfold eventMass
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ U.powerset, (D : ℝ) * (t-r) := by
      refine sum_le_sum fun S hS => ?_
      rw [← sub_mul]
      have hprice : 0 ≤ (D : ℝ) * (t-r) := by positivity
      by_cases hp : P S
      · rw [hit_true hp, mul_one]
        have hST := card_le_card (mem_powerset.mp hS)
        have hr := sub_nonneg.mpr p.rt.2.2.1.le
        have ht := sub_nonneg.mpr p.rt.2.2.2.le
        unfold atom
        calc
          _ ≤ (t ^ #S - r ^ #S) * (1-t)^(#U-#S) := by
            rw [sub_mul]
            exact sub_le_sub_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ ht (sub_le_sub_left p.order 1) _)
              (pow_nonneg hd.le _)) _
          _ ≤ t ^ #S - r ^ #S := mul_le_of_le_one_right
            (sub_nonneg.mpr (pow_le_pow_left₀ hd.le p.order _))
            (pow_le_one₀ ht (sub_le_self _ p.rt.2.1.le))
          _ ≤ _ := (power_change _ _ hd.le p.order p.rt.2.2.2.le _).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hST.trans hU)) hnn)
      · rwa [hit_false hp, mul_zero]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hU
      apply le_trans (mul_le_mul_of_nonneg_right hpow (by positivity))
      exact le_of_eq (by ring)

theorem linear_bound (p : Control D r t b ε η)
    (U : B → Finset V) (A Z : V → Prop) (x : B) (X : B → Finset V)
    (hU : 3 ≤ #(U x) ∧ #(U x) ≤ D) (ha : active U A Z x X) :
    (∑ S ∈ (U x).powerset, atom (U x) t S * hit (reconnect A Z X x S) *
      shift (U x) t (fun _ => ε) S) ≤ -(b^D * ε) * hit (rich U A Z x X) := by
  let P := reconnect A Z X x
  let T := ((U x).powersetCard 3).filter P
  let f : Finset V → ℝ := fun F => (multiplicity (U x) P F : ℝ) * ε - ε
  have he := p.tilt
  have hf (F) (hF : F ∈ T) : 0 ≤ f F := by
    obtain ⟨hF', hc⟩ := mem_filter.mp hF
    have hmul := positive_multiplicity (mem_powersetCard.mp hF').1 ha.1 hc
    have hcast : (1:ℝ) ≤ multiplicity (U x) P F := by exact_mod_cast hmul
    exact sub_nonneg.mpr (le_mul_of_one_le_left he.le hcast)
  have hsum : ε * hit (rich U A Z x X) ≤ ∑ F ∈ T, f F := by
    by_cases h : rich U A Z x X
    · obtain ⟨F,hF,hm⟩ := rich_triple h
      refine le_trans ?_ (single_le_sum hf hF)
      have hm' : (2:ℝ) ≤ multiplicity (U x) P F := by exact_mod_cast hm
      rw [hit_true h, mul_one]
      unfold f
      nlinarith only [mul_le_mul_of_nonneg_right hm' he.le]
    · rw [hit_false h, mul_zero]
      exact sum_nonneg hf
  have hmass := p.mass_lower p.order le_rfl hU.2 hU.1
  have hprod := mul_le_mul hmass hsum (mul_nonneg he.le (hit_nonneg _))
    ((show 0 ≤ b^D from pow_nonneg p.margin.le _).trans hmass)
  rw [linear_shift _ _ _ hU.1 p.rt.2.2.2, gather _ _ _ (reconnect_inc _ _ _ _)]
  unfold T f P at hprod
  rw [sum_sub_distrib] at hprod
  linarith only [hprod]

theorem local_switch (p : Control D r t b ε η)
    (U : B → Finset V) (A Z : V → Prop) (x : B) (X : B → Finset V)
    (hU : 3 ≤ #(U x) ∧ #(U x) ≤ D) :
    eventMass (U x).powerset (tilted (U x) t (fun _ => ε)) (reconnect A Z X x) -
    eventMass (U x).powerset (atom (U x) r) (reconnect A Z X x) ≤
      (D * 2^D * (t-r) + η^2) * hit (active U A Z x X) -
      (2*b^D*ε) * hit (rich U A Z x X) := by
  by_cases h : active U A Z x X
  · have hδ := expand_delta (U x) t (fun _ => ε) (reconnect A Z X x) h.1
    have hlin := p.linear_bound U A Z x X hU h
    have hsq := p.quadratic_bound hU.2 (reconnect A Z X x)
    have hind := p.independent_increase hU.2 (reconnect A Z X x)
    rw [hit_true h, mul_one]
    linarith only [hδ, hlin, hsq, hind]
  · rw [hit_false h, hit_false (mt rich_active h), mul_zero, mul_zero, sub_self, sub_nonpos]
    have hconst (W : Finset V → ℝ) (hw : ∑ S ∈ (U x).powerset, W S = 1) :
        eventMass (U x).powerset W (reconnect A Z X x) = hit (reconnect A Z X x ∅) := by
      have hh (S) (hS : S ∈ (U x).powerset) :
          reconnect A Z X x S ↔ reconnect A Z X x ∅ := by
        refine ⟨fun hs => ?_, reconnect_inc _ _ _ _ (empty_subset _)⟩
        by_contra hn
        exact h ⟨hn, reconnect_inc _ _ _ _ (mem_powerset.mp hS) hs⟩
      calc
        _ = ∑ S ∈ (U x).powerset, W S * hit (reconnect A Z X x ∅) :=
          sum_congr rfl fun S hS => by rw [hh S hS]
        _ = _ := by rw [← sum_mul, hw, one_mul]
    rw [hconst _ (tilted_normal _ _ _), hconst _ (atom_normal _ _)]

theorem averaged_switch [Fintype B] (p : Control D r t b ε η)
    {U : B → Finset V} {A Z : V → Prop} (hsq : squareCondition U A Z)
    (x : B) (hU : 3 ≤ #(U x) ∧ #(U x) ≤ D)
    (W W' : B → Finset V → ℝ) (hn : ∀ y, ∑ S ∈ (U y).powerset, W y S = 1)
    (hw : ∀ y, ∀ S ∈ (U y).powerset, b^D/4 ≤ W y S)
    (he : ∀ y, y ≠ x → W' y = W y)
    (h0 : W x = atom (U x) r) (h1 : W' x = tilted (U x) t (fun _ => ε)) :
    expectation U W' (fun X => hit (crosses A Z X)) ≤
      expectation U W (fun X => hit (crosses A Z X)) := by
  let c := (D : ℝ) * 2^D * (t-r) + η^2
  let g := 2*b^D*ε
  have hnn : ∀ y, ∀ S ∈ (U y).powerset, 0 ≤ W y S :=
    fun y S hS => p.κpos.le.trans (hw y S hS)
  let ac := expectation U W (fun X => hit (active U A Z x X))
  let rc := expectation U W (fun X => hit (rich U A Z x X))
  have hrc : 0 ≤ rc := eventMass_nonneg _ _ _ (likelihood_nonneg hnn)
  have hprice : c * ac - g * rc ≤ 0 := by
    have hrt := sub_nonneg.mpr p.order
    have hc : 0 ≤ c := by unfold c; positivity
    apply le_of_mul_le_mul_left _ p.κpos
    have hact : b^D/4 * ac ≤ (D:ℝ)^2 * rc := active_mass p.κpos hn hw hsq x hU.2
    have hpr : (D:ℝ)^2 * c ≤ b^D/4 * g := p.price
    linarith only [mul_le_mul_of_nonneg_left hact hc, mul_le_mul_of_nonneg_right hpr hrc]
  have hr (w : B → Finset V → ℝ) (h : ∀ y, y ≠ x → w y = W y) :
      expectation U w (fun X => hit (crosses A Z X)) =
      expectation U W (fun X => eventMass (U x).powerset (w x) (reconnect A Z X x)) :=
    resample x (hn x) h _
  rw [hr W' he, hr W (fun _ _ => rfl), h0, h1, ← sub_nonpos]
  refine le_trans ?_ hprice
  simp only [ac, rc, expectation, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun X hX => ?_
  have h := mul_le_mul_of_nonneg_left (p.local_switch U A Z x X hU)
    (likelihood_nonneg hnn X hX)
  unfold c g
  linarith only [h]

end Control

end StarGap
