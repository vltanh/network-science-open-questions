module

public import RankTilt.SmoothLaw

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

private theorem star_generic {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    (Z : Fintype (I ≃ V)) (w : (I ≃ V) → ℝ) (K : ℝ)
    (hw : ∀ π, 0 ≤ w π) (hk : 0 ≤ K)
    (hf : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ @assigned (I ≃ V) I V Z (fun σ => σ) U a, w π) ≤ K ^ U.card)
    (T : Finset I) (H : V → Finset V) (D k : ℕ) (hD : ∀ i, (H i).card ≤ D) :
    (∑ π ∈ (@univ _ Z).filter (fun π : I ≃ V =>
      ∃ i ∈ T, k ≤ ((T.erase i).filter fun j => π j ∈ H (π i)).card), w π) ≤
      T.card * (2:ℝ)^T.card * (Fintype.card V * K) * (D*K)^k := by
  have hZ : Z = @Equiv.instFintype I V _ _ _ _ := Subsingleton.elim _ _
  subst Z
  exact starBound w K hw hk hf T H D k hD

variable {V : Type} [Fintype V] {m D t : ℕ}
variable {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}

omit [Fintype V] in
theorem level_def (Δ : Finset V → ℝ) (π : Fin m ≃ V) (ht : t ≤ m) :
    level Δ π t = Δ (sites (block m) π t)/(t*(2*(t:ℝ)-1)) := by
  rw [level,fraction,sites_card (block_windows _) _ ht]

theorem level_bounds (h : terminalModel D H Δ charge) (π : Fin m ≃ V) (ht : t ∈ Ioc 0 m) :
    0 ≤ level Δ π t ∧ level Δ π t < 1 ∧
      Real.exp (stepLog Δ π t) ≤ 2*t := by
  let S := sites (block m) π t
  let b := (t:ℝ)*(2*t-1)
  have ht' : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
  have hb : 0 < b := by unfold b; nlinarith
  have he := h.eligible S
  rw [sites_card (block_windows _) _ (mem_Ioc.mp ht).2] at he
  have hx : 0 < b-Δ S := by unfold b; linarith
  have hh : level Δ π t = Δ S / b := level_def _ π (mem_Ioc.mp ht).2
  rw [stepLog,hh]
  refine ⟨div_nonneg (h.model.2.1 S).1 hb.le,(div_lt_one hb).mpr (by linarith),?_⟩
  rw [show 1-Δ S/b=(b-Δ S)/b by field_simp, Real.exp_neg,
    Real.exp_log (by positivity),inv_div,div_le_iff₀ hx]
  unfold b
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) t)]

theorem level_one (h : terminalModel D H Δ charge) (π : Fin m ≃ V) (hm : 0 < m) :
    level Δ π 1 = 0 := by
  have hx := h.eligible (sites (block m) π 1)
  rw [sites_card (block_windows m) π hm] at hx
  have hh : Δ (sites (block m) π 1) = 0 := by
    push_cast at hx
    linarith [(h.model.2.1 (sites (block m) π 1)).1]
  rw [level_def _ _ hm,hh,zero_div]

private theorem level_star {I : Type} {R : ℕ → Finset I} (hr : windows m R)
    (h : interactionModel D H Δ charge) {a : ℝ} (ht : t ≤ m) (π : I ≃ V)
    (hx : 2*(t:ℝ)*a < Δ (sites R π t)) :
    ∃ i ∈ R t, ⌈a⌉₊ ≤ ((R t).erase i |>.filter fun j => π j ∈ H (π i)).card := by
  by_contra! hn
  have hb : (∑ e ∈ sites R π t, ((H e ∩ (sites R π t).erase e).card:ℝ)) ≤ t*a := by
    conv_lhs => arg 1; rw [sites]
    rw [sum_map]
    refine le_trans ?_ (show (∑ _ ∈ R t, a) = t*a by rw [sum_const,nsmul_eq_mul,hr.1 _ ht]).le
    refine sum_le_sum (fun i hi => ?_)
    rw [Equiv.coe_toEmbedding,live_neighbors]
    exact le_of_not_ge fun h => (hn i hi).not_ge (Nat.ceil_le.mpr h)
  linarith [(h.2.1 (sites R π t)).2.2.1]

/-- A large forbidden fraction requires a live star with many leaves. -/
theorem levelTail {V : Type} [Fintype V] {m D t : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {F : (Fin m ≃ V) → ℝ} (hd : interactionModel D H Δ charge) (hp : pinned F)
    (ht : t ∈ Ioc 0 m) {α : ℝ} (ha : 0 < α) :
    mean F 1 (fun π => if α < level Δ π t then 1 else 0) ≤ levelCost m D t α := by
  have hm := (mem_Ioc.mp ht).1.trans_le (mem_Ioc.mp ht).2
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty V := ⟨(Classical.arbitrary (Fin m ≃ V)) ⟨0,hm⟩⟩
  let a := α*((t:ℝ)-1)
  have hh := star_generic (inferInstance : Fintype (Fin m ≃ V)) (tilted F 1)
    (pinFactor 200 m) (fun π => (tilted_pos _ _ _).le)
    (by unfold pinFactor; positivity) hp (block m t) H D ⌈a⌉₊ hd.1
  rw [(block_windows m).1 t (mem_Ioc.mp ht).2,show Fintype.card V = m from regime_card] at hh
  unfold mean
  simp only [mul_ite,mul_one,mul_zero,←sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (tilted_pos _ _ _).le)) hh
  intro π hπ
  obtain ⟨hπ,hx⟩ := mem_filter.mp hπ
  have ht' : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
  rw [level_def _ _ (mem_Ioc.mp ht).2,lt_div_iff₀ (by nlinarith)] at hx
  simp only [mem_filter]
  refine ⟨hπ,level_star (block_windows m) hd (mem_Ioc.mp ht).2 π ?_⟩
  unfold a
  nlinarith

def visits {V : Type} {m : ℕ} (Δ : Finset V → ℝ) (α : ℝ) (π : Fin m ≃ V) : ℝ :=
  (((Ioc 1 m).filter fun t => α < level Δ π t).card:ℝ)

omit [Fintype V] in
theorem visit_nonneg (Δ : Finset V → ℝ) (α : ℝ) (π : Fin m ≃ V) :
    0 ≤ visits Δ α π := Nat.cast_nonneg _

theorem visit_eq (hd : terminalModel D H Δ charge) (π : Fin m ≃ V)
    {α : ℝ} (ha : 0 < α) :
    visits Δ α π = ∑ t ∈ Ioc 0 m, if α < level Δ π t then 1 else 0 := by
  rw [sum_boole]
  unfold visits
  congr 2
  ext t
  simp only [mem_filter,mem_Ioc]
  by_cases ht : t = 1 ∧ 0 < m
  · rw [ht.1,level_one hd π ht.2]
    simp [ha.not_gt]
  exact and_congr (by omega) Iff.rfl

omit [Fintype V] in
private theorem visit_exp (Δ : Finset V → ℝ) (π : Fin m ≃ V)
    (α : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (b*visits Δ α π) ≤
      1 + ∑ t ∈ Ioc 1 m, Real.exp (b*t) * (if α < level Δ π t then 1 else 0) := by
  let A := (Ioc 1 m).filter fun t => α < level Δ π t
  simp only [mul_ite,mul_one,mul_zero,←sum_filter]
  change Real.exp (b*(A.card:ℝ)) ≤ 1 + ∑ t ∈ A, Real.exp (b*t)
  rcases A.eq_empty_or_nonempty with he|he
  · simp [he]
  let a := A.max' he
  have ht : A ⊆ Ioc 0 a := fun t ht =>
    mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp ht).1).1,le_max' _ _ ht⟩
  have hc : (A.card:ℝ) ≤ a :=
    Nat.cast_le.mpr (by simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card ht)
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hb)).trans
    ((single_le_sum (f:=fun t : ℕ => Real.exp (b*t))
      (fun _ _ => (Real.exp_pos _).le) (max'_mem A he)).trans (le_add_of_nonneg_left zero_le_one))

theorem levelCost_nonneg (m D t : ℕ) (α : ℝ) : 0 ≤ levelCost m D t α := by
  unfold levelCost pinFactor
  positivity

theorem visitCost_one (m D : ℕ) (L α : ℝ) : 1 ≤ visitCost m D L α :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (levelCost_nonneg _ _ _ _))

variable [Nonempty (Fin m ≃ V)]

theorem visitMoment {F : (Fin m ≃ V) → ℝ} (h : interactionModel D H Δ charge)
    (hp : pinned F) {α L : ℝ} (ha : 0 < α) (hL : 0 ≤ L) :
    mean F 1 (fun π => Real.exp (2*L*visits Δ α π)) ≤ visitCost m D L α := by
  refine (mean_mono F 1 (fun π => visit_exp Δ π α (show 0 ≤ 2*L by positivity))).trans ?_
  simp only [mean_add,mean_const,mean_sum,mean_scale]
  exact add_le_add le_rfl (sum_le_sum fun t ht =>
    mul_le_mul_of_nonneg_left
      (levelTail h hp (Ioc_subset_Ioc (Nat.zero_le 1) le_rfl ht) ha) (Real.exp_pos _).le)

end RankTilt
