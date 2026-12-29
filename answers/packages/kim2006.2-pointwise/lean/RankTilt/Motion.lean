module

public import RankTilt.Cheap

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D t k q : ℕ}
variable {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
variable {π : Fin m ≃ V} {L α γ δ τ : ℝ} {σ : Equiv.Perm (Fin m)} {a : Fin m → V}

private theorem normalize_inside {x y w : ℝ} (hw : 0 ≤ w) (ht : q < t)
    (h : x-y ≤ q*(2*(q:ℝ)-1)+w) :
    x/(t*(2*(t:ℝ)-1)) ≤ y/(t*(2*(t:ℝ)-1))+insideRatio q t+w/t^2 := by
  have hp : (1:ℝ) ≤ t := by exact_mod_cast Nat.zero_lt_of_lt ht
  have ht' : 0 < (t:ℝ) := by linarith
  have hB : 0 < (t:ℝ)*(2*(t:ℝ)-1) := mul_pos ht' (by linarith)
  have h₁ : (q*(2*(q:ℝ)-1))/(t*(2*(t:ℝ)-1)) ≤ insideRatio q t := by
    unfold insideRatio
    have h₀ : 0 < 2*(t:ℝ)-1 := by linarith
    field_simp
    nlinarith [Nat.cast_lt (α:=ℝ) |>.mpr ht]
  have h₂ : w/(t*(2*(t:ℝ)-1)) ≤ w/t^2 := by
    exact div_le_div_of_nonneg_left hw (by positivity) (by nlinarith)
  have hh := div_le_div_of_nonneg_right h hB.le
  rw [sub_div,add_div] at hh
  linarith

def perturbation (H : V → Finset V) (charge : Finset V → V → ℝ)
    (q : ℕ) (a : Fin m → V) (π : Fin m ≃ V) (σ : Equiv.Perm (Fin m)) (t : ℕ) : ℝ :=
  4*((∑ e ∈ sites (block m) (σ.symm.trans π) t, touches H (block m q) a e) / (t:ℝ)^2) +
    ∑ i ∈ block m q, blocker (block m) charge π t (π (σ i))

theorem perturbation_nonneg (hd : interactionModel D H Δ charge) (π : Fin m ≃ V)
    (a : Fin m → V) (σ : Equiv.Perm (Fin m)) (q t : ℕ) :
    0 ≤ perturbation H charge q a π σ t := by
  refine add_nonneg (mul_nonneg (by norm_num) (div_nonneg ?_ (sq_nonneg _)))
    (sum_nonneg fun _ _ => blocker_nonneg hd _ _ _ _)
  exact sum_nonneg fun _ _ => (touches_bounds _ _ _ _).1

theorem moved_level (hd : terminalModel D H Δ charge) (ht : t ∈ Ioc q m)
    (ha : ∀ i ∈ block m q, π i = a i) (hl : localized (block m q) σ)
    (hc : ∀ i ∈ block m q, σ i ∈ cheap k q charge δ π) :
    level Δ π t ≤ level Δ (σ.symm.trans π) t + insideRatio q t +
      perturbation H charge q a π σ t := by
  obtain ⟨ht₀,ht₁⟩ := mem_Ioc.mp ht
  obtain ⟨hs,hb⟩ := exterior_changes ht₀.le hl hc
  let I := sites (block m) π q
  let S := sites (block m) π t
  let T := sites (block m) (σ.symm.trans π) t
  have hI : I ⊆ S := by
    intro v hv
    unfold I at hv
    rw [sites_mem] at hv
    exact (sites_mem _ _ _ _).mpr ((block_windows _).2 ht₀.le hv)
  have hi : I.card = q := sites_card (block_windows m) π (ht₀.le.trans ht₁)
  have hh := hd.inside S T I hI hs
  rw [hi,add_assoc] at hh
  have hn : 0 ≤ 4*(∑ e ∈ I, ((H e ∩ T).card:ℝ)) + ∑ i ∈ T \ S, charge S i :=
    add_nonneg (by positivity) (sum_nonneg fun i _ => ((hd.model.2.1 _).2.2.2.1 i).1)
  rw [level_def _ _ ht₁,level_def _ _ ht₁]
  refine (normalize_inside hn ht₀ hh).trans (add_le_add_right ?_ _)
  rw [add_div,mul_div_assoc,perturbation]
  refine add_le_add (le_of_eq ?_) (blocked_sites hd.model hb)
  rw [touches_sum]
  unfold I sites
  rw [sum_map]
  congr 2
  exact sum_congr rfl (fun i h => by simp [T,sites,ha i h])

def exposure (H : V → Finset V) (k q : ℕ) (a : Fin m → V) (π : Fin m ≃ V) : ℝ :=
  ∑ i, liveTime (block m) m k q i * touches H (block m q) a (π i)

theorem perturbation_total (hd : interactionModel D H Δ charge) (hq : q ≤ m)
    (hc : ∀ i ∈ block m q, σ i ∈ cheap k q charge δ π) (a : Fin m → V) :
    (∑ t ∈ Ioc (max k q) m, perturbation H charge q a π σ t) ≤
      4*exposure H k q a (σ.symm.trans π) + q*δ := by
  unfold perturbation exposure
  rw [sum_add_distrib,←mul_sum,liveTime_eval]
  apply add_le_add_right
  rw [sum_comm]
  have hh : q*δ = ∑ _ ∈ block m q, δ := by
    rw [sum_const,nsmul_eq_mul,(block_windows _).1 _ hq]
  rw [hh]
  refine sum_le_sum fun i hi => le_trans ?_ (cheap_spec (hc i hi)).2
  exact sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc (le_max_left _ _) le_rfl) fun _ _ _ => blocker_nonneg hd _ _ _ _

private theorem moved_step (hd : terminalModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (ht : t ∈ Ioc q m) (ha : ∀ i ∈ block m q, π i = a i)
    (hl : localized (block m q) σ) (hc : ∀ i ∈ block m q, σ i ∈ cheap k q charge δ π)
    (hm : moderate Δ q L π) :
    stepLog Δ π t ≤
      (if k < t then gain (level Δ (σ.symm.trans π) t) else 0) +
      -Real.log (1-insideRatio q t) +
      secantCost L γ*(α*insideRatio q t+(if k < t then perturbation H charge q a π σ t else 0)) +
      L*(if t ≤ k then 1 else 0) +
      L*(if (t:ℝ)-q < γ*q then 1 else 0) +
      L*(if α < level Δ (σ.symm.trans π) t then 1 else 0) := by
  have hL := (show (0:ℝ) ≤ 1 by norm_num).trans hs.large
  have hγ := hs.gamma.1
  have hh := hm t ht
  have hg := secant_nonneg hs.large hγ
  have hb := inside_nonneg q t
  have hi := (mem_Ioc.mp ht).1
  have hn := neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (inside_lt hi).le)
    (sub_le_self (1:ℝ) hb))
  have hf : 0 ≤ (if k < t then gain (level Δ (σ.symm.trans π) t) else 0) := by
    split
    · exact (gain_range hd.model _).1
    exact le_rfl
  have hp := perturbation_nonneg hd.model π a σ q t
  have he : 0 ≤ secantCost L γ*(α*insideRatio q t+
      (if k < t then perturbation H charge q a π σ t else 0)) := by
    apply mul_nonneg hg
    apply add_nonneg (mul_nonneg hs.alpha.1.le hb)
    split <;> positivity
  have hc₁ : 0 ≤ L*(if t ≤ k then (1:ℝ) else 0) := by split <;> positivity
  have hc₂ : 0 ≤ L*(if (t:ℝ)-q < γ*q then (1:ℝ) else 0) := by split <;> positivity
  have hc₃ : 0 ≤ L*(if α < level Δ (σ.symm.trans π) t then (1:ℝ) else 0) := by
    split <;> positivity
  have hx := add_nonneg (add_nonneg hf hn) he
  by_cases h₁ : t ≤ k
  · rw [ite_eq_left h₁,mul_one]
    linarith only [hh,hx,hc₂,hc₃]
  by_cases h₂ : (t:ℝ)-q < γ*q
  · rw [ite_eq_left h₂,mul_one]
    linarith only [hh,hx,hc₁,hc₃]
  by_cases h₃ : α < level Δ (σ.symm.trans π) t
  · rw [ite_eq_left h₃,mul_one]
    linarith only [hh,hx,hc₁,hc₂]
  have ht' : t ∈ Ioc 0 m := Ioc_subset_Ioc (Nat.zero_le _) le_rfl ht
  simp only [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_left (lt_of_not_ge h₁),
    mul_zero,add_zero]
  exact upper_secant hs.large hγ hs.alpha.2
    ⟨(level_bounds hd _ ht').1,le_of_not_gt h₃⟩ hb
    (inside_gap hi hs.gamma (le_of_not_gt h₂)) hp (level_bounds hd _ ht').2.1 hh
    (moved_level hd ht ha hl hc)

private theorem near_count {b : ℝ} (hb : 0 ≤ b) :
    (∑ t ∈ Ioc q m, if (t:ℝ)-q < b then 1 else 0) ≤ b := by
  rw [sum_boole]
  have hh : (Ioc q m).filter (fun t : ℕ => (t:ℝ)-q < b) ⊆ Ioc q (q+⌊b⌋₊) := by
    intro t ht
    obtain ⟨hs,hr⟩ := mem_filter.mp ht
    have hi := (mem_Ioc.mp hs).1
    have hu : (t-q:ℕ) ≤ ⌊b⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hi.le]; exact hr.le)
    exact mem_Ioc.mpr ⟨hi,by omega⟩
  have h := card_le_card hh
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hb)

theorem moved_sum (hd : terminalModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (ha : ∀ i ∈ block m q, π i = a i) (hl : localized (block m q) σ)
    (hc : ∀ i ∈ block m q, σ i ∈ cheap k q charge δ π) (hm : moderate Δ q L π) :
    (∑ t ∈ Ioc q m, stepLog Δ π t) ≤
      (∑ t ∈ Ioc q m, -Real.log (1-insideRatio q t)) +
        (L*(k+γ*q)+secantCost L γ*q*(α+δ)) + orderGain m k (block m) Δ (σ.symm.trans π) +
        (L*visits Δ α (σ.symm.trans π)+4*secantCost L γ*exposure H k q a (σ.symm.trans π)) := by
  let ρ := σ.symm.trans π
  have hL := (show (0:ℝ) ≤ 1 by norm_num).trans hs.large
  have hg := secant_nonneg hs.large hs.gamma.1
  have h := sum_le_sum (s := Ioc q m) (fun _ ht => moved_step hd hs ht ha hl hc hm)
  simp only [sum_add_distrib, ←mul_sum] at h
  have hu := Ioc_subset_Ioc (Nat.zero_le q) (le_refl m)
  have h₁ : (∑ t ∈ Ioc q m, if k < t then gain (level Δ ρ t) else 0) ≤
      orderGain m k (block m) Δ ρ := by
    rw [order_cut]
    refine sum_le_sum_of_subset_of_nonneg hu fun t _ _ => ?_
    split
    · exact (gain_range hd.model _).1
    exact le_rfl
  have h₂ : (∑ t ∈ Ioc q m, if α < level Δ ρ t then 1 else 0) ≤ visits Δ α ρ := by
    rw [visit_eq hd _ hs.alpha.1]
    exact sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => by split <;> positivity
  have h₃ : (∑ t ∈ Ioc q m, if t ≤ k then (1:ℝ) else 0) ≤ k := by
    rw [sum_boole]
    have he : (Ioc q m).filter (· ≤ k) ⊆ Ioc 0 k := by
      intro t ht
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hu (mem_filter.mp ht).1)).1,(mem_filter.mp ht).2⟩
    simpa only [Nat.card_Ioc,Nat.sub_zero] using Nat.cast_le (α := ℝ) |>.mpr (card_le_card he)
  have h₄ := near_count (m:=m) (q:=q) (mul_nonneg hs.gamma.1.le (Nat.cast_nonneg (α:=ℝ) q))
  have h₅ : (∑ t ∈ Ioc q m, if k < t then perturbation H charge q a π σ t else 0) ≤
      4*exposure H k q a ρ + q*δ := by
    rw [←sum_filter,show (Ioc q m).filter (k < ·) = Ioc (max k q) m by
      ext t; simp only [mem_Ioc,mem_filter]; omega]
    exact perturbation_total hd.model hs.stop hc a
  have h₆ := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (inside_tail hs.start m) hs.alpha.1.le) h₅) hg
  linarith only [h,h₁,h₆,mul_le_mul_of_nonneg_left h₂ hL,mul_le_mul_of_nonneg_left h₃ hL,
    mul_le_mul_of_nonneg_left h₄ hL]

end RankTilt
