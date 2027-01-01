module

public import CliqueSubdivisions.GoodStep

/-! Uniform second-moment and routing estimates over the positive window. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

theorem unready_clique (D L : ℕ) (S : EdgeSet n) :
    unready (⊤ : SimpleGraph (Fin (D+1))) D L S ↔
      hubs D (D+1) S ∧ ¬ Nonempty (Router (host S) (D+1) L) := by
  simp only [unready,clique_demand,Nat.add_sub_cancel,le_refl,↓reduceIte]
  constructor
  · rintro ⟨h,hr⟩
    refine ⟨h,fun r => hr ⟨r,?_⟩⟩
    intro d hd
    rw [ite_eq_left hd.le]
    exact h.trans (supply_antitone _ hd.le)
  · exact fun h => ⟨h.1,fun he => h.2 he.1⟩

private theorem early_step {D : ℕ} {a b : ℝ} (hn : 0 < n) (ha : 0 < a)
    {m : Fin (n.choose 2)} (hm : m ∈ steps n D a b) :
    (n:ℝ) < 2 * (m.val + 1 : ℝ) := by
  have ht := ha.trans (mem_filter.mp hm).2.1
  unfold rescaled at ht
  have hh := (lt_div_iff₀ (width_pos hn D)).mp ht
  push_cast at hh
  linarith

private theorem window_size {D : ℕ} (hD : 4 ≤ D) {a b : ℝ} (hn : 0 < n)
    (ha : 0 < a) (hab : a < b) : ((steps n D a b).card : ℝ) ≤ (b + 1) * width n D := by
  have hw : 1 ≤ width n D := by
    apply Real.one_le_rpow (by exact_mod_cast hn)
    have hd : (4:ℝ) ≤ D := by exact_mod_cast hD
    exact sub_nonneg.mpr ((div_le_iff₀ (show (0:ℝ) < D by linarith)).mpr (by linarith))
  have hb := ha.trans hab
  let s := steps n D a b
  change (s.card : ℝ) ≤ _
  rcases s.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  let i := s.min' he
  let j := s.max' he
  have hi : i ∈ s := s.min'_mem he
  have hj : j ∈ s := s.max'_mem he
  have hc : s.card ≤ j.val + 1 - i.val := by
    rw [← Nat.card_Icc,← card_image_of_injective s Fin.val_injective]
    apply card_le_card
    intro r hr
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hr
    exact mem_Icc.mpr ⟨s.min'_le m hm,s.le_max' m hm⟩
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  have hij : i.val ≤ j.val := s.min'_le j hj
  rw [Nat.cast_sub (by omega)] at hc'
  have hl := early_step hn ha hi
  have hu := (div_le_iff₀ (width_pos hn D)).mp (mem_filter.mp hj).2.2
  push_cast at hu hc'
  nlinarith [mul_nonneg hb.le (width_pos hn D).le]

private theorem step_estimate (P good bad : Finset (Fin n) → Prop) (m : Fin n)
    {U δ : ℝ} (hU : 0 ≤ U)
    (hp : (∑ π : Equiv.Perm (Fin n), if good (through π m) then uniformOrder π *
      ((pivots P (through π m)).card : ℝ)^2 else 0) ≤ U^2)
    (hb : prob uniformOrder (fun π => good (through π m) ∧ bad (through π m)) ≤ δ) :
    stepCost P good bad m ≤ U * Real.sqrt δ / (m.val + 1 : ℝ) := by
  let N := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hp' : (∑ π : Equiv.Perm (Fin n), if good (through π m) then
      ((pivots P (through π m)).card : ℝ)^2 else 0) ≤ N * U^2 := by
    apply (inv_mul_le_iff₀ hN).mp
    simpa only [mul_sum,mul_ite,mul_zero,N,uniformOrder] using hp
  have hb' : (∑ π : Equiv.Perm (Fin n), if good (through π m) ∧ bad (through π m)
      then (1:ℝ) else 0) ≤ N * δ := by
    apply (inv_mul_le_iff₀ hN).mp
    simp only [mul_sum,mul_ite,mul_zero,mul_one]
    unfold prob uniformOrder at hb
    unfold N
    convert hb using 3
  have h := Real.sqrt_le_sqrt
    (mul_le_mul hp' hb' (by apply sum_nonneg; intro π _; split <;> norm_num) (by positivity))
  rw [show N * U^2 * (N * δ) = (N * U)^2 * δ by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at h
  unfold stepCost
  rw [div_mul_eq_div_div_swap]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ hN]
  exact h.trans_eq (by ring)

theorem profile_control (H : SimpleGraph (Fin k)) (D : ℕ) (hD : 4 ≤ D) (L : ℕ → ℕ → ℕ)
    (hg : ∀ a b ε : ℝ, 0 < a → a < b → 0 < ε →
      ∃ (good : ∀ n, Fin (n.choose 2) → EdgeSet n → Prop) (C : ℝ) (δ : ℕ → ℝ),
        0 < C ∧ (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, 1 - ε ≤ prob uniformOrder (fun π : Ordering n =>
          ∀ m ∈ steps n D a b, good n m (through π m))) ∧
        ∀ᶠ n in atTop, ∀ m ∈ steps n D a b,
          (∑ π : Ordering n, if good n m (through π m) then uniformOrder π *
            ((pivots (hubs D (demand H D)) (through π m)).card : ℝ)^2 else 0) ≤
            (C * (n:ℝ)^(1/(D:ℝ)))^2 ∧
          prob uniformOrder (fun π : Ordering n => good n m (through π m) ∧
            unready H D (L n (m.val+1)) (through π m)) ≤ δ n) :
    ProfileControl H D L := by
  intro a b ε ha hab hε
  obtain ⟨good,C,δ,hC,_,hδ,hg',hstep⟩ := hg a b ε ha hab hε
  refine ⟨good,hg',?_⟩
  have h := hδ.sqrt.const_mul ((b+1)*2*C)
  rw [Real.sqrt_zero,mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => sum_nonneg fun _ _ =>
      div_nonneg (Real.sqrt_nonneg _) (by positivity)
  filter_upwards [hstep,eventually_gt_atTop 0] with n hs hn
  let U := C * (n:ℝ)^(1/(D:ℝ))
  have hU : 0 < U := by unfold U; positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let R := U * Real.sqrt (δ n) / ((n:ℝ)/2)
  have hR : 0 ≤ R := by unfold R; positivity
  calc
    _ ≤ ∑ _m ∈ steps n D a b, R := by
      apply sum_le_sum
      intro m hm
      have ht := step_estimate _ _ _ m hU.le (hs m hm).1 (hs m hm).2
      exact ht.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [early_step hn ha hm]))
    _ = ((steps n D a b).card:ℝ) * R := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((b+1) * width n D) * R :=
      mul_le_mul_of_nonneg_right (window_size hD hn ha hab) hR
    _ = (b+1)*2*C * Real.sqrt (δ n) := by
      unfold R U width
      rw [Real.rpow_sub hn',Real.rpow_one]
      have : 0 < (n:ℝ)^(1/(D:ℝ)) := by positivity
      field_simp

end

end CliqueSubdivisions
