module

public import FiberBound.GrowthCurve
public import FiberBound.GrowthWinners
public import FiberBound.GrowthState

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Growth

open MeasureTheory Real

variable {G V : Type} [Group G] {R : V → V → Prop} {S : Finset G}
variable (e : G ≃ V) {K : Finset V} (hk : K.Nonempty)

def early (K : Finset V) (r : ℝ) (ω : G → ℝ) (v : V) : Finset V :=
  if ω ∈ quiet (centers e K v) r then {v} else sample e K ω v

include hk in
lemma early_part (r : ℝ) (ω : G → ℝ) : cells (early e K r ω) := by
  have hc := sample_cells e hk ω
  refine ⟨fun v => ?_,fun v w h => ?_⟩
  · unfold early
    split
    · exact mem_singleton_self _
    · exact hc.1 _
  · by_cases hv : ω ∈ quiet (centers e K v) r
    · rw [early,ite_eq_left hv,mem_singleton] at h
      rw [h]
    rw [early,ite_eq_right hv] at h
    have hw : ω ∉ quiet (centers e K w) r := by
      intro hq
      have hn : (centers e K w).Nonempty := card_pos.mp (by simpa using card_pos.mpr hk)
      have h' := quiet_union hn hq ((mem_sample e hk _ _ _).mp h).symm
      exact hv (mem_quiet.mpr fun i hi => mem_quiet.mp h' i (mem_union_right _ hi))
    rw [early,early,ite_eq_right hw,ite_eq_right hv,hc.2 _ _ h]

include hk in
lemma early_read (r : ℝ) : readable (early e K r) := by
  intro v B
  have h : (fun ω => early e K r ω v ∈ B) =
      fun ω => if ω ∈ quiet (centers e K v) r then {v} ∈ B else sample e K ω v ∈ B := by
    funext ω
    unfold early
    split <;> rfl
  apply measurableSet_setOfPred.mpr
  rw [h]
  exact Measurable.ite (quiet_measurable _ _) measurable_const
    (measurableSet_setOfPred.mp (sample_readable e hk v B))

/-- The first priority family allocates the early cells. -/
def initial (e : G ≃ V) {K : Finset V} (hk : K.Nonempty) (r : ℝ) : State e where
  cell z := early e K r z.1
  late z v := z.1 ∈ quiet (centers e K v) r
  part z := early_part e hk r z.1
  read v B := (early_read e hk r v B).preimage measurable_fst
  meas v := measurableSet_setOfPred.mp ((quiet_measurable _ _).preimage measurable_fst)
  cell_move g z v := by
    change early e K r (actOnLabels (Equiv.mulLeft g) z.1) _ = _
    simp only [early,centers_move,quiet_map,sample_equiv e hk]
    split <;> simp
  late_move g z v := by
    rw [centers_move]
    exact quiet_map _ _ _ _
  single _ _ h := ite_eq_left h

include hk in
lemma initial_mass (u : ℝ) (hu : 0 ≤ u) :
    (initial e hk (exp (-u/K.card))).mass = exp (-u) := by
  have hn : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hk
  have hr : exp (-u/K.card) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le)
  have h : {z | (initial e hk (exp (-u/K.card))).late z (e 1)} =
      quiet (centers e K (e 1)) (exp (-u/K.card)) ×ˢ (Set.univ : Set (G → ℝ)) := by
    ext z
    simp [initial]
  rw [State.mass,h,prob,measureReal_prod_prod,probReal_univ,mul_one,quiet_prob _ _ (exp_pos _).le hr,
    card_centers,←exp_natCast_mul,mul_div_cancel₀ _ hn.ne']

include hk in
lemma early_retained (s : G) (u : ℝ) (hu : 0 ≤ u) :
    factor (overlap e K s / K.card) u ≤
      ∫ ω, (if e s ∈ early e K (exp (-u/K.card)) ω (e 1) then (1:ℝ) else 0) ∂priorities G := by
  let A := centers e K (e 1)
  let B := centers e K (e s)
  let r := exp (-u/K.card)
  have hn : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hk
  have ha : A.Nonempty := card_pos.mp (by simpa [A] using card_pos.mpr hk)
  have hx : ((A ∪ B).card:ℝ) = 2*K.card-overlap e K s := by
    have h : ((A ∪ B).card:ℝ) + (A ∩ B).card = A.card + (B.card:ℝ) := by
      exact_mod_cast card_union_add_card_inter A B
    unfold overlap
    dsimp [A,B] at h ⊢
    rw [card_centers,card_centers] at h
    linarith
  have hr : r ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le)
  have hq : (priorities G).real (quiet (A ∪ B) r) = exp (-(2-overlap e K s/K.card)*u) := by
    rw [quiet_prob _ _ (exp_pos _).le hr]
    rw [←exp_natCast_mul,hx]
    congr 1
    field_simp
  have hi := (early_read e hk r).int (μ := priorities G) (e 1)
    (fun F => if e s ∈ F then 1 else 0) 1 (fun _ => by split <;> simp)
  have hp := integral_mono
    (integrable_finsetSum (A ∩ B) (fun i _ => quick_int (A ∪ B) r i)) hi
    (fun ω => (quick_bound ha B r ω).trans (by
      by_cases h : ω ∈ quiet A r
      · rw [ite_eq_right (show ¬(ω ∉ quiet A r ∧ _) from fun a => a.1 h)]
        split <;> norm_num
      · rw [early,ite_eq_right h]
        split
        · rename_i h'
          rw [ite_eq_left ((mem_sample e hk _ _ _).mpr h'.2)]
        · split <;> norm_num))
  rw [integral_finsetSum _ (fun i _ => quick_int (A ∪ B) r i)] at hp
  have hw (i : G) (hi : i ∈ A ∩ B) :
      (∫ ω, quick (A ∪ B) r i ω ∂priorities G) =
        (1-(priorities G).real (quiet (A ∪ B) r))/((A ∪ B).card:ℝ) :=
    quick_mean (mem_union_left _ (mem_inter.mp hi).1) r
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,hq,hx] at hp
  refine le_trans (le_of_eq ?_) hp
  unfold factor
  rw [show 2-overlap e K s/K.card = (2*K.card-overlap e K s)/K.card by field_simp,
    div_div_div_cancel_right₀ hn.ne']
  change _ = overlap e K s * _
  ring

include hk in
lemma initial_bound (he : cayley R e S) (hs : S.Nonempty) (u : ℝ) (hu : 0 ≤ u) :
    curve S.card (meanCell (induced R) K) u ≤ (initial e hk (exp (-u/K.card))).value R := by
  let t := meanCell (induced R) K
  let x (s : G) := overlap e K s / K.card
  let r := exp (-u/K.card)
  have hd : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hn : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hk
  have ht : t ≤ S.card := he.score_le ⟨K,hk,rfl⟩
  have hx (s : G) (_ : s ∈ S) : 0 ≤ x s := by unfold x overlap; positivity
  have hx' (s : G) (_ : s ∈ S) : x s ≤ 1 := (div_le_one hn).mpr (overlap_le _ _ _)
  have hm : ∑ s ∈ S, x s = S.card*(t/S.card) := by
    unfold x
    rw [←sum_div,sum_overlap e he,mul_div_cancel₀ _ hd.ne']
    rfl
  rw [curve_eq hd,State.value,initial_mass e hk u hu]
  refine add_le_add ?_ le_rfl
  refine (factor_sum S x (t/S.card) u hu hx hx' ((div_le_one hd).mpr ht) hm).trans ?_
  have hi (s : G) (_ : s ∈ S) : Integrable
      (fun ω => if e s ∈ early e K r ω (e 1) then (1:ℝ) else 0) (priorities G) :=
    (early_read e hk r).int (e 1) (fun F => if e s ∈ F then 1 else 0)
      1 (fun _ => by split <;> simp)
  have hf : (initial e hk r).score R =
      ∫ ω, induced R (early e K r ω (e 1)) (e 1) ∂priorities G := by
    simp only [State.score,State.degree,initial,prob]
    simpa only [probReal_univ,one_smul] using integral_fun_fst (ν := priorities G)
      (μ := priorities G) (fun ω => induced R (early e K r ω (e 1)) (e 1))
  rw [hf]
  simp_rw [he.degree,one_mul]
  rw [integral_finsetSum S hi]
  exact sum_le_sum fun s _ => early_retained e hk s u hu

end FiberBound.Growth
