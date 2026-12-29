module

public import RankTilt.Components
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D t : ℕ} [Nonempty (Fin m ≃ V)]
variable {F : (Fin m ≃ V) → ℝ}

theorem block_windows (m : ℕ) : windows m (block m) := by
  refine ⟨fun t ht => ?_,fun t t' ht i hi => ?_⟩
  · rw [block,Fin.card_filter_val_lt,min_eq_right ht]
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 ht⟩

private theorem live_generic {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    (Z : Fintype (I ≃ V)) (w : (I ≃ V) → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (hf : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ @assigned (I ≃ V) I V Z (fun σ => σ) U a, w π) ≤ K ^ U.card)
    (T : Finset I) (B : Finset V) :
    (∑ π ∈ (@univ _ Z).filter (fun π => B ⊆ T.map π.toEmbedding), w π) ≤ (T.card*K)^B.card := by
  have hZ : Z = @Equiv.instFintype I V _ _ _ _ := Subsingleton.elim _ _
  subst Z
  have h := liveBound w K hk hf T ∅ B (fun _ => Classical.arbitrary I) (by simp)
  rw [card_empty,pow_zero,one_mul] at h
  have he : univ.filter (fun π : I ≃ V => B ⊆ T.map π.toEmbedding) =
      livePinned T ∅ B (fun _ => Classical.arbitrary I) := by
    ext π
    simp only [livePinned,mem_filter,mem_univ,true_and,notMem_empty,forall_false,implies_true]
    exact ⟨fun h x hx => (sites_mem (fun _ => T) π 0 x).mp (h hx),
      fun h x hx => (sites_mem (fun _ => T) π 0 x).mpr (h x hx)⟩
  rw [he]
  exact h

theorem live_pinned (hm : 0 < m) (hf : pinned F) (ht : t ≤ m) (U : Finset V) :
    mean F 1 (fun π => if U ⊆ sites (block m) π t then 1 else 0) ≤
      (t*pinFactor 200 m)^U.card := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty V := ⟨(Classical.arbitrary (Fin m ≃ V)) ⟨0,hm⟩⟩
  have hk : 0 ≤ pinFactor 200 m := by unfold pinFactor; positivity
  have h := live_generic (inferInstance : Fintype (Fin m ≃ V)) (tilted F 1) _ hk hf (block m t) U
  rw [(block_windows m).1 _ ht] at h
  unfold mean
  simp only [mul_ite,mul_one,mul_zero,←sum_filter]
  exact h

private theorem count_moment (hm : 0 < m) (hf : pinned F) (ht : t ≤ m)
    (U : Finset V) (hu : U.card ≤ D) :
    mean F 1 (fun π => (2:ℝ)^(U ∩ sites (block m) π t).card) ≤
      Real.exp (D*t*pinFactor 200 m) := by
  have he (S : Finset V) : (2:ℝ)^(U ∩ S).card =
      ∑ T ∈ U.powerset, if T ⊆ S then 1 else 0 := by
    have h : U.powerset.filter (· ⊆ S) = (U ∩ S).powerset := by
      ext T
      simp only [mem_filter,mem_powerset,subset_inter_iff]
    rw [sum_boole,h,card_powerset]
    push_cast
    rfl
  have hk : 0 ≤ pinFactor 200 m := by unfold pinFactor; positivity
  have he' : (∑ T ∈ U.powerset, (t*pinFactor 200 m)^T.card) =
      ∏ _ ∈ U, (1+t*pinFactor 200 m) := by
    rw [prod_one_add]
    simp
  simp only [he,mean_sum]
  refine (sum_le_sum fun T _ => live_pinned hm hf ht T).trans ?_
  rw [he']
  refine (Real.prod_one_add_le_exp_sum U (fun _ => show 0 ≤ (t:ℝ)*pinFactor 200 m by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  gcongr

private theorem count_cost (k m D t : ℕ) (h : loadCap m D t < k) :
    Real.exp (D*t*pinFactor 200 m)*(m+1:ℝ)^8 ≤ (2:ℝ)^k := by
  have hk : 0 ≤ (D:ℝ)*t*pinFactor 200 m := by unfold pinFactor; positivity
  rw [←Real.exp_log (show 0 < (m:ℝ)+1 by positivity),←Real.exp_natCast_mul,←Real.exp_add]
  conv_rhs => rw [←Real.exp_log (show (0:ℝ)<2 by norm_num),←Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  unfold loadCap at h
  push_cast
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]

def event {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  mean F 1 (fun x => if P x then 1 else 0)

theorem event_eq {Ω : Type} [Fintype Ω] (F : Ω → ℝ)
    (P : Ω → Prop) [DecidablePred P] :
    event F P = mean F 1 (fun x => if P x then 1 else 0) := by
  unfold event
  congr 1
  funext x
  split <;> simp_all

theorem event_union {Ω I : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ)
    (P : Ω → Prop) (S : Finset I) (Q : I → Ω → Prop)
    (h : ∀ x, P x → ∃ i ∈ S, Q i x) :
    event F P ≤ ∑ i ∈ S, event F (Q i) := by
  unfold event
  rw [←mean_sum]
  refine mean_mono F 1 (fun x => ?_)
  rw [sum_boole]
  split
  · rename_i hx
    obtain ⟨i,hi,hh⟩ := h x hx
    exact Nat.one_le_cast.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩)
  positivity

private theorem load_tail (hm : 0 < m) (hf : pinned F) (ht : t ≤ m)
    (U : Finset V) (hu : U.card ≤ D) :
    event F (fun π => loadCap m D t < ((U ∩ sites (block m) π t).card : ℝ)) ≤
      1/(m+1:ℝ)^8 := by
  let A := Real.exp (D*t*pinFactor 200 m)
  have h (π : Fin m ≃ V) :
      A*(m+1:ℝ)^8 * (if loadCap m D t < ((U ∩ sites (block m) π t).card : ℝ) then 1 else 0) ≤
      (2:ℝ)^(U ∩ sites (block m) π t).card := by
    split
    · rename_i hh
      rw [mul_one]
      exact count_cost _ _ _ _ hh
    rw [mul_zero]
    positivity
  have hw := (mean_mono F 1 h).trans (count_moment hm hf ht U hu)
  rw [mean_scale,mul_assoc] at hw
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact hw) (show 0 < A from Real.exp_pos _)

private theorem cap_failure (hm : 0 < m) (hf : pinned F) {H : V → Finset V}
    (hH : ∀ i, (H i).card ≤ D) :
    event F (fun π => ¬capped D H π) ≤ (m:ℝ)^2/(m+1:ℝ)^8 := by
  let B (t : ℕ) (i : V) (π : Fin m ≃ V) :=
    loadCap m D t < ((H i ∩ sites (block m) π t).card : ℝ)
  refine (event_union F _ (Ioc 0 m ×ˢ univ) (fun x => B x.1 x.2) ?_).trans ?_
  · intro π hπ
    unfold capped at hπ
    push Not at hπ
    obtain ⟨t,ht,i,hi⟩ := hπ
    exact ⟨(t,i),mem_product.mpr ⟨ht,mem_univ _⟩,hi⟩
  have hc : Fintype.card V = m := regime_card
  refine (sum_le_sum (fun x hx => load_tail hm hf (mem_Ioc.mp (mem_product.mp hx).1).2
      (H x.2) (hH x.2))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_product,Nat.card_Ioc,Nat.sub_zero,card_univ,hc,Nat.cast_mul]
  ring

private theorem early_failure (hm : 0 < m) (hf : pinned F) {J : V → Finset V}
    (hJ : ∀ i, (J i).card ≤ D) {h : ℕ} (hh : h ≤ m) :
    event F (fun π => ¬separated h J π) ≤ m*D*(h*pinFactor 200 m)^2 := by
  let T := univ.sigma fun i => (J i).erase i
  let B (x : Σ _ : V, V) (π : Fin m ≃ V) := {x.1,x.2} ⊆ sites (block m) π h
  refine (event_union F _ T B ?_).trans ?_
  · intro π hπ
    unfold separated at hπ
    push Not at hπ
    obtain ⟨i,hi,j,hj,hj',hn⟩ := hπ
    refine ⟨⟨i,j⟩,mem_sigma.mpr ⟨mem_univ _,mem_erase.mpr ⟨hn.symm,hj⟩⟩,?_⟩
    simpa only [B,insert_subset_iff,singleton_subset_iff] using And.intro hi hj'
  have ht (x) (hx : x ∈ T) : event F (B x) ≤ (h*pinFactor 200 m)^2 := by
    have hn : x.1 ≠ x.2 := (mem_erase.mp (mem_sigma.mp hx).2).1.symm
    rw [event_eq F (fun π => {x.1,x.2} ⊆ sites (block m) π h)]
    simpa only [card_pair hn] using live_pinned hm hf hh {x.1,x.2}
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hc : Fintype.card V = m := regime_card
  have hs : T.card ≤ m * D := by
    unfold T
    rw [card_sigma]
    apply le_trans (sum_le_sum (fun i _ => card_erase_le.trans (hJ i)))
    rw [sum_const,card_univ,hc,smul_eq_mul]
  exact_mod_cast hs

/-- Prescribed-rank bounds control live degrees at every time and exclude early contacts. -/
theorem controlledMass {V : Type} [Fintype V] {m ℓ D h : ℕ} [Nonempty (Fin m ≃ V)]
    {H J : V → Finset V} {F : (Fin m ≃ V) → ℝ} (hm : 0 < m) (hh : h ≤ m)
    (hH : pairModel (2*ℓ) H) (hJ : ∀ i, (J i).card ≤ D) (hf : pinned F) :
    1 - exceptional m D h ≤ mean F 1
      (fun π => if controlled ℓ D h H J π then 1 else 0) := by
  let A (π : Fin m ≃ V) := ¬capped (2*ℓ) H π
  let B (π : Fin m ≃ V) := ¬capped D J π
  let C (π : Fin m ≃ V) := ¬separated h J π
  have h₁ : event F A ≤ (m:ℝ)^2/(m+1:ℝ)^8 :=
    cap_failure hm hf (fun i => (hH.1 i).le)
  have h₂ : event F B ≤ (m:ℝ)^2/(m+1:ℝ)^8 := cap_failure hm hf hJ
  have h₃ : event F C ≤ m*D*(h*pinFactor 200 m)^2 := early_failure hm hf hJ hh
  have hx (π : Fin m ≃ V) : 1 - (if A π then (1:ℝ) else 0) -
      (if B π then 1 else 0) - (if C π then 1 else 0) ≤
      (if controlled ℓ D h H J π then 1 else 0) := by
    unfold controlled A B C
    split_ifs <;> norm_num
    grind
  have h' := mean_mono F 1 hx
  rw [mean_sub,mean_sub,mean_sub,mean_const] at h'
  rw [event_eq F A] at h₁
  rw [event_eq F B] at h₂
  rw [event_eq F C] at h₃
  unfold exceptional
  rw [mul_div_assoc]
  linarith

end RankTilt
